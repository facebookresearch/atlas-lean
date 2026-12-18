/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BalancedMinimumEvolution.Reduction
public import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Complexity.Karp.HamPathCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import Mathlib.Tactic.Linarith

/-!
# Polynomial-time machine for the 3-COLOR to BALANCED MINIMUM EVOLUTION reduction

This module builds a multi-stack Turing machine (`TM2`) component that computes `reduceBME` on
raw bit strings in cubic time (`O((|x| + 3)³)` steps) and wraps it with
`Cslib.Complexity.Host.isPolyTime_reduction` to establish `isPolyTime_reduceBME`.

Given a bit string `x` on stack `X`:
1. Phase 1 parses `p₀` in unary onto `P0` and validates every edge `(u, v)` (`u < p₀` and
   `v < p₀`), pushing both orientations `(u, v)` and `(v, u)` of each non-loop edge onto stack `E`,
   followed by the six directed edges of the disjoint triangle on `{p₀, p₀ + 1, p₀ + 2}`.
   Any truncated input or out-of-range endpoint jumps to `bad`, which emits `bitEncode noBME`
   (`[false, false, false, true]`) onto the empty output stack `un .O`.
2. Phase 2 computes `n = 16 * (p₀ + 3)` on counters `I` and `J` and `D = 8 * (p₀ + 3)` on `D`,
   then writes the matrix terminator and the threshold `bitEncode (1, 2 ^ D)` onto `un .O`.
3. Phase 3 runs nested `forLoop_le` loops over `I` and `J` (iterating row and column indices down
   from `n - 1` to `0`), scanning `E` for each pair `(i, j)` and prepending `oneCellBits` or
   `zeroCellBits` (plus `[true, false]` at the end of each row) onto `un .O`.
4. Phase 4 moves `n` from `I` to `un .A` and runs the embedded `PolynomialEncoding.UnaryNat`
   component to prepend `delimit (Computability.encodeNat n)` onto `un .O`.

The unary-reader helper `readU` follows the pattern in
`CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Prepare` and
`CSLibExt.Computability.Complexity.Karp.BinaryCspEmit`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BalancedMinimumEvolution

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding Cslib.CookLevin Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding

namespace Machine

/-! ### Stacks, alphabets and labels -/

/-- Stacks of the reduction component. -/
private inductive K
  | X | E | E' | P0 | I | I' | J | J' | U | V | T1 | T2 | D | un (k : EmitSS.K)
  deriving DecidableEq

private def allK : List K :=
  [.X, .E, .E', .P0, .I, .I', .J, .J', .U, .V, .T1, .T2, .D,
    .un .X, .un .O, .un .A, .un .H, .un .N, .un .M, .un .C, .un .S1, .un .S2,
    .un .Y, .un .Z, .un .T, .un .L, .un .R, .un .Rt]

private theorem allK_nodup : allK.Nodup := by decide

private theorem mem_allK (k : K) : k ∈ allK := by
  cases k with
  | un k => cases k <;> decide
  | _ => decide

private instance instFintypeK : Fintype K := Fintype.ofList allK mem_allK

/-- Stack alphabets of the reduction component. -/
@[reducible] private def Γ : K → Type
  | .X | .E | .E' => Bool
  | .un k => EmitSS.Γ k
  | _ => Unit

private instance instFintypeΓ (k : K) : Fintype (Γ k) := by
  cases k with
  | un k => cases k <;> infer_instance
  | _ => infer_instance

/-- The six directed edges of the disjoint triangle on `{p₀, p₀ + 1, p₀ + 2}`, as offsets from
`p₀`. -/
private def triOffset : Fin 6 → ℕ × ℕ
  | ⟨0, _⟩ => (2, 1)
  | ⟨1, _⟩ => (1, 2)
  | ⟨2, _⟩ => (2, 0)
  | ⟨3, _⟩ => (0, 2)
  | ⟨4, _⟩ => (1, 0)
  | ⟨5, _⟩ => (0, 1)

/-- Control labels of the reduction component. -/
private inductive Lab
  | rdP0 | edLoop | rdU | rdV
  | cmpUP0 | rUP0_1 (o : Ordering) | rUP0_2 (o : Ordering)
  | cmpVP0 | rVP0_1 (o : Ordering) | rVP0_2 (o : Ordering)
  | cmpUV | rUV_1 (o : Ordering) | rUV_2 (o : Ordering)
  | drU | drV
  | pushUV1 | pushUV2 | pushUV3 | pushUV4 | pushVU1 | pushVU2 | pushVU3 | pushVU4
  | triB1 (i : Fin 6) | triB2 (i : Fin 6) | triA1 (i : Fin 6) | triA2 (i : Fin 6)
  | add3 | scaleP | emitL1 | emitL2 | emitL3
  | outerHead | outerBody | outerRest | innerHead | innerRest
  | scan (f : Bool) | scU (f : Bool) | scV (f : Bool)
  | scCmpU (f : Bool) | scRU1 (f : Bool) (o : Ordering) | scRU2 (f : Bool) (o : Ordering)
  | scCmpV (f : Bool) | scRV1 (f : Bool) (o : Ordering) | scRV2 (f : Bool) (o : Ordering)
  | scDrainU (f : Bool) | scDrainV (f : Bool) | restoreE (f : Bool) | emitCell (f : Bool)
  | mvN | bin (l : UnaryNat.Lab) | bad | done
  deriving DecidableEq

private def baseLabs : List Lab :=
  [.rdP0, .edLoop, .rdU, .rdV,
    .cmpUP0, .rUP0_1 .lt, .rUP0_1 .eq, .rUP0_1 .gt, .rUP0_2 .lt, .rUP0_2 .eq, .rUP0_2 .gt,
    .cmpVP0, .rVP0_1 .lt, .rVP0_1 .eq, .rVP0_1 .gt, .rVP0_2 .lt, .rVP0_2 .eq, .rVP0_2 .gt,
    .cmpUV, .rUV_1 .lt, .rUV_1 .eq, .rUV_1 .gt, .rUV_2 .lt, .rUV_2 .eq, .rUV_2 .gt,
    .drU, .drV,
    .pushUV1, .pushUV2, .pushUV3, .pushUV4, .pushVU1, .pushVU2, .pushVU3, .pushVU4,
    .add3, .scaleP, .emitL1, .emitL2, .emitL3,
    .outerHead, .outerBody, .outerRest, .innerHead, .innerRest,
    .mvN, .bad, .done]

private def nonBinLabs : List Lab :=
  baseLabs ++
    (List.finRange 6).flatMap (fun i => [.triB1 i, .triB2 i, .triA1 i, .triA2 i]) ++
    [false, true].flatMap (fun f =>
      [.scan f, .scU f, .scV f, .scCmpU f, .scCmpV f,
        .scDrainU f, .scDrainV f, .restoreE f, .emitCell f] ++
      [Ordering.lt, .eq, .gt].flatMap (fun o =>
        [.scRU1 f o, .scRU2 f o, .scRV1 f o, .scRV2 f o]))

private instance instFintypeLab : Fintype Lab where
  elems := nonBinLabs.toFinset ∪ Finset.univ.image Lab.bin
  complete l := by
    simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
    cases l with
    | bin u => exact Or.inr ⟨u, rfl⟩
    | triB1 i | triB2 i | triA1 i | triA2 i =>
      exact Or.inl (by fin_cases i <;> decide)
    | rUP0_1 o | rUP0_2 o | rVP0_1 o | rVP0_2 o | rUV_1 o | rUV_2 o =>
      exact Or.inl (by cases o <;> decide)
    | scan f | scU f | scV f | scCmpU f | scCmpV f | scDrainU f | scDrainV f
      | restoreE f | emitCell f =>
      exact Or.inl (by cases f <;> decide)
    | scRU1 f o | scRU2 f o | scRV1 f o | scRV2 f o =>
      exact Or.inl (by cases f <;> cases o <;> decide)
    | _ => exact Or.inl (by decide)

/-- Stack embedding of the unary-to-binary converter `UnaryNat`. -/
private def unEmb : SEmb EmitSS.Γ Γ where
  e := K.un
  inj _ _ h := K.un.inj h
  ι _ := Equiv.refl _

/-- Label mapping for the embedded unary-to-binary converter. -/
private def binLabel : UnaryNat.Lab → Lab
  | .done => .done
  | l => .bin l

/-- Unary reader from stack `X` onto a counter stack `c`; jumps to `bad` if `X` runs out. -/
private def readU (c : K) (u : Γ c) (self next : Lab) : TM2.Stmt Γ Lab Bool :=
  .peek .X (fun _ o => o.isNone) <| .branch id (.goto fun _ => .bad) <|
    .pop .X (fun _ o => o.getD false) <| .branch id
      (.push c (fun _ => u) (.goto fun _ => self)) (.goto fun _ => next)

/-- Next label after pushing triangle edge `i`. -/
private def triNext (i : Fin 6) : Lab :=
  if h : i.val + 1 < 6 then .triB1 ⟨i.val + 1, h⟩ else .add3

/-- Program of the reduction component. -/
private def prog : Lab → TM2.Stmt Γ Lab Bool
  | .rdP0 => readU .P0 () .rdP0 .edLoop
  | .edLoop => .peek .X (fun _ o => o.isNone) <| .branch id
      (.goto fun _ => .triB1 ⟨0, by decide⟩) (.goto fun _ => .rdU)
  | .rdU => readU .U () .rdU .rdV
  | .rdV => readU .V () .rdV .cmpUP0
  | .cmpUP0 => cmpStep .U .P0 .T1 .T2 () () .cmpUP0 (.rUP0_1 .lt) (.rUP0_1 .eq) (.rUP0_1 .gt)
  | .rUP0_1 o => xfer .T1 [⟨.U, ()⟩] (.rUP0_1 o) (.rUP0_2 o)
  | .rUP0_2 o => xfer .T2 [⟨.P0, ()⟩] (.rUP0_2 o) (if o = .lt then .cmpVP0 else .bad)
  | .cmpVP0 => cmpStep .V .P0 .T1 .T2 () () .cmpVP0 (.rVP0_1 .lt) (.rVP0_1 .eq) (.rVP0_1 .gt)
  | .rVP0_1 o => xfer .T1 [⟨.V, ()⟩] (.rVP0_1 o) (.rVP0_2 o)
  | .rVP0_2 o => xfer .T2 [⟨.P0, ()⟩] (.rVP0_2 o) (if o = .lt then .cmpUV else .bad)
  | .cmpUV => cmpStep .U .V .T1 .T2 () () .cmpUV (.rUV_1 .lt) (.rUV_1 .eq) (.rUV_1 .gt)
  | .rUV_1 o => xfer .T1 [⟨.U, ()⟩] (.rUV_1 o) (.rUV_2 o)
  | .rUV_2 o => xfer .T2 [⟨.V, ()⟩] (.rUV_2 o) (if o = .eq then .drU else .pushUV1)
  | .drU => xfer .U [] .drU .drV
  | .drV => xfer .V [] .drV .edLoop
  | .pushUV1 => emit .E [false] .pushUV2
  | .pushUV2 => xfer .V [⟨.E, true⟩, ⟨.T2, ()⟩] .pushUV2 .pushUV3
  | .pushUV3 => emit .E [false] .pushUV4
  | .pushUV4 => xfer .U [⟨.E, true⟩, ⟨.T1, ()⟩] .pushUV4 .pushVU1
  | .pushVU1 => emit .E [false] .pushVU2
  | .pushVU2 => xfer .T1 [⟨.E, true⟩] .pushVU2 .pushVU3
  | .pushVU3 => emit .E [false] .pushVU4
  | .pushVU4 => xfer .T2 [⟨.E, true⟩] .pushVU4 .edLoop
  | .triB1 i => emitR .E (List.replicate (triOffset i).2 true ++ [false]) (.triB2 i)
  | .triB2 i => xfer .P0 [⟨.E, true⟩, ⟨.T1, ()⟩] (.triB2 i) (.triA1 i)
  | .triA1 i => emitR .E (List.replicate (triOffset i).1 true ++ [false]) (.triA2 i)
  | .triA2 i => xfer .T1 [⟨.E, true⟩, ⟨.P0, ()⟩] (.triA2 i) (triNext i)
  | .add3 => emit .P0 [(), (), ()] .scaleP
  | .scaleP => .pop .P0 (fun _ o => o.isSome) <| .branch id
      (pushList .I (cnt () 16) <| pushList .J (cnt () 16) <| pushList .D (cnt () 8) <|
        .goto fun _ => .scaleP)
      (.goto fun _ => .emitL1)
  | .emitL1 => emitR (.un .O) [true] .emitL2
  | .emitL2 => xferE .D (.un .O) [false] .emitL2 .emitL3
  | .emitL3 => emitR (.un .O) [false, true, true, false] .outerHead
  | .outerHead => forHead .I .I' () .outerBody .outerRest
  | .outerBody => emitR (.un .O) [true, false] .innerHead
  | .outerRest => xfer .I' [⟨.I, ()⟩] .outerRest .mvN
  | .innerHead => forHead .J .J' () (.scan false) .innerRest
  | .innerRest => xfer .J' [⟨.J, ()⟩] .innerRest .outerHead
  | .scan f => .peek .E (fun _ o => o.isNone) <| .branch id
      (.goto fun _ => .restoreE f) (.goto fun _ => .scU f)
  | .scU f => .pop .E (fun _ o => o.getD false) <| .branch id
      (.push .E' (fun _ => true) <| .push .U (fun _ => ()) <| .goto fun _ => .scU f)
      (.push .E' (fun _ => false) <| .goto fun _ => .scV f)
  | .scV f => .pop .E (fun _ o => o.getD false) <| .branch id
      (.push .E' (fun _ => true) <| .push .V (fun _ => ()) <| .goto fun _ => .scV f)
      (.push .E' (fun _ => false) <| .goto fun _ => .scCmpU f)
  | .scCmpU f => cmpStep .U .I .T1 .T2 () () (.scCmpU f)
      (.scRU1 f .lt) (.scRU1 f .eq) (.scRU1 f .gt)
  | .scRU1 f o => xfer .T1 [⟨.U, ()⟩] (.scRU1 f o) (.scRU2 f o)
  | .scRU2 f o => xfer .T2 [⟨.I, ()⟩] (.scRU2 f o) (if o = .eq then .scCmpV f else .scDrainU f)
  | .scCmpV f => cmpStep .V .J .T1 .T2 () () (.scCmpV f)
      (.scRV1 f .lt) (.scRV1 f .eq) (.scRV1 f .gt)
  | .scRV1 f o => xfer .T1 [⟨.V, ()⟩] (.scRV1 f o) (.scRV2 f o)
  | .scRV2 f o => xfer .T2 [⟨.J, ()⟩] (.scRV2 f o) (.scDrainU (f || (o == .eq)))
  | .scDrainU f => xfer .U [] (.scDrainU f) (.scDrainV f)
  | .scDrainV f => xfer .V [] (.scDrainV f) (.scan f)
  | .restoreE f => moveB .E' .E some id (.restoreE f) (.emitCell f)
  | .emitCell f => emitR (.un .O) (if f then oneCellBits else zeroCellBits) .innerHead
  | .mvN => xfer .I [⟨.un .A, EmitSS.U⟩] .mvN (.bin (.emit .hv))
  | .bin l => mapS unEmb binLabel (UnaryNat.prog true l)
  | .bad => emitR (.un .O) [false, false, false, true] .done
  | .done => .halt

private theorem embeds_bin : Embeds unEmb binLabel (UnaryNat.prog true) prog := by
  intro l
  cases l with
  | done => exact Or.inr rfl
  | _ => exact Or.inl rfl

/-! ### Phase 1: parsing and edge validation -/

private theorem readU_run {c : K} {u : Γ c} {self next : Lab} (hcX : c ≠ .X)
    (hp : prog self = readU c u self next) :
    ∀ (r : List Bool) (v : Bool) (S : ∀ k, List (Γ k)), S .X = r →
      match readUnaryLength r with
      | some (m, r') =>
        ∃ v' S', Run prog (m + 1) ⟨some self, v, S⟩ ⟨some next, v', S'⟩ ∧
          S' .X = r' ∧ S' c = cnt u m ++ S c ∧ ∀ k, k ≠ .X → k ≠ c → S' k = S k
      | none =>
        ∃ v' S', Run prog (r.length + 1) ⟨some self, v, S⟩ ⟨some .bad, v', S'⟩ ∧
          ∀ k, k ≠ .X → k ≠ c → S' k = S k := by
  intro r
  induction r with
  | nil =>
    intro v S hX
    have hstep : TM2.stepAux (prog self) v S = ⟨some .bad, true, S⟩ := by
      simp [hp, readU, TM2.stepAux, hX]
    exact ⟨true, S, Run.single hstep, fun _ _ _ => rfl⟩
  | cons b r ih =>
    intro v S hX
    cases b with
    | false =>
      have hstep : TM2.stepAux (prog self) v S = ⟨some next, false, update S .X r⟩ := by
        simp [hp, readU, TM2.stepAux, hX]
      refine ⟨false, update S .X r, Run.single hstep, update_self _ _ _,
        by simp [update_of_ne hcX], fun k hkX _ => update_of_ne hkX _ _⟩
    | true =>
      let S₁ := update (update S .X r) c (u :: S c)
      have hstep : TM2.stepAux (prog self) v S = ⟨some self, true, S₁⟩ := by
        simp [hp, readU, TM2.stepAux, hX, S₁, update_of_ne hcX]
      have hX1 : S₁ .X = r := by simp [S₁, update_of_ne hcX.symm]
      have hrec := ih true S₁ hX1
      simp only [readUnaryLength]
      cases hr : readUnaryLength r with
      | none =>
        rw [hr] at hrec
        obtain ⟨v', S', hrun, hfr⟩ := hrec
        refine ⟨v', S', (Run.single hstep).trans hrun |>.of_eq (by simp; omega),
          fun k hkX hkc => ?_⟩
        rw [hfr k hkX hkc]
        simp [S₁, update_of_ne hkc, update_of_ne hkX]
      | some p =>
        obtain ⟨m, r'⟩ := p
        rw [hr] at hrec
        obtain ⟨v', S', hrun, hX', hc', hfr⟩ := hrec
        refine ⟨v', S', (Run.single hstep).trans hrun |>.of_eq (by omega), hX', ?_,
          fun k hkX hkc => ?_⟩
        · rw [hc']
          simp only [S₁, update_self]
          have hshift : cnt u m ++ [u] = u :: cnt u m :=
            (List.replicate_succ' (n := m) (a := u)).symm.trans
              (List.replicate_succ (n := m) (a := u))
          calc cnt u m ++ u :: S c
              = (cnt u m ++ [u]) ++ S c := by simp
            _ = u :: cnt u m ++ S c := by rw [hshift]
        · rw [hfr k hkX hkc]
          simp [S₁, update_of_ne hkc, update_of_ne hkX]

/-- Directed edges pushed onto stack `E` when scanning `es` in order onto an accumulator `acc`. -/
private def pushDirEdges : List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], acc => acc
  | (u, v) :: es, acc =>
    pushDirEdges es (if u = v then acc else (v, u) :: (u, v) :: acc)

/-- The six triangle edges added by `addTri`. -/
private def triEdges (p₀ : ℕ) : List (ℕ × ℕ) :=
  [(p₀, p₀ + 1), (p₀ + 1, p₀), (p₀, p₀ + 2), (p₀ + 2, p₀), (p₀ + 1, p₀ + 2), (p₀ + 2, p₀ + 1)]

/-- Full directed edge list present on stack `E` after Phase 1. -/
private def machineEdges (p₀ : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  triEdges p₀ ++ pushDirEdges es []

private theorem mem_pushDirEdges_iff (es acc : List (ℕ × ℕ)) (a b : ℕ) :
    (a, b) ∈ pushDirEdges es acc ↔
      (a, b) ∈ acc ∨ ∃ e ∈ es, e.1 ≠ e.2 ∧ ((a, b) = (e.1, e.2) ∨ (a, b) = (e.2, e.1)) := by
  induction es generalizing acc with
  | nil => simp [pushDirEdges]
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    simp only [pushDirEdges]
    rw [ih]
    by_cases huv : u = v
    · subst huv
      simp only [ite_true, List.mem_cons, exists_eq_or_imp, ne_eq, not_true_eq_false, false_and,
        false_or]
    · simp only [ite_eq_right huv, List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro ((h | h | h) | hex)
        · exact Or.inr (Or.inl ⟨huv, Or.inr h⟩)
        · exact Or.inr (Or.inl ⟨huv, Or.inl h⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inr hex)
      · rintro (h | ⟨_, h | h⟩ | hex)
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inl (Or.inl h)
        · exact Or.inr hex

private theorem mem_machineEdges_iff (p₀ : ℕ) (es : List (ℕ × ℕ)) (a b : ℕ) :
    (a, b) ∈ machineEdges p₀ es ↔ (a, b) ∈ augEdges p₀ es := by
  simp only [machineEdges, triEdges, augEdges, List.mem_append, mem_pushDirEdges_iff,
    List.not_mem_nil, false_or, List.mem_flatMap, List.mem_filter, decide_eq_true_eq,
    List.mem_cons, or_false, and_assoc]

private theorem length_edgeBits_pushDirEdges (es acc : List (ℕ × ℕ)) :
    (edgeBits (pushDirEdges es acc)).length ≤ 2 * (edgeBits es).length + (edgeBits acc).length := by
  induction es generalizing acc with
  | nil => simp [pushDirEdges, edgeBits]
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    simp only [pushDirEdges]
    have he : (edgeBits ((u, v) :: es)).length = u + v + 2 + (edgeBits es).length := by
      rw [HamVerify.edgeBits_cons]; simp; omega
    by_cases huv : u = v
    · simp only [huv, ite_true]
      have hstep := ih acc
      rw [huv] at he
      omega
    · simp only [ite_eq_right huv]
      have hstep := ih ((v, u) :: (u, v) :: acc)
      have h2 : (edgeBits ((v, u) :: (u, v) :: acc)).length =
          2 * (u + v + 2) + (edgeBits acc).length := by
        rw [HamVerify.edgeBits_cons, HamVerify.edgeBits_cons]; simp; omega
      omega

private theorem length_edgeBits_machineEdges (p₀ : ℕ) (es : List (ℕ × ℕ)) :
    (edgeBits (machineEdges p₀ es)).length ≤ 12 * p₀ + 24 + 2 * (edgeBits es).length := by
  have h1 : (edgeBits (machineEdges p₀ es)).length =
      (edgeBits (triEdges p₀)).length + (edgeBits (pushDirEdges es [])).length := by
    simp [machineEdges, edgeBits]
  have h2 : (edgeBits (triEdges p₀)).length = 12 * p₀ + 24 := by
    simp only [triEdges, HamVerify.edgeBits_cons, List.length_append, List.length_cons,
      List.length_replicate, HamVerify.edgeBits_nil, List.length_nil]
    omega
  have h3 := length_edgeBits_pushDirEdges es []
  simp only [HamVerify.edgeBits_nil, List.length_nil, add_zero] at h3
  omega

private theorem pushPair_run (u v : ℕ) (v₀ : Bool) (S : ∀ k, List (Γ k))
    (hU : S .U = cnt () u) (hV : S .V = cnt () v) (hT1 : S .T1 = []) (hT2 : S .T2 = []) :
    ∃ v' S', Run prog (2 * u + 2 * v + 8) ⟨some .pushUV1, v₀, S⟩ ⟨some .edLoop, v', S'⟩ ∧
      S' .E = edgeBits ((v, u) :: (u, v) :: []) ++ S .E ∧
      S' .U = [] ∧ S' .V = [] ∧ S' .T1 = [] ∧ S' .T2 = [] ∧
      ∀ k, k ≠ .E → k ≠ .U → k ≠ .V → k ≠ .T1 → k ≠ .T2 → S' k = S k := by
  have r1 : Run prog 1 ⟨some .pushUV1, v₀, S⟩ ⟨some .pushUV2, v₀, update S .E (false :: S .E)⟩ := by
    simpa using emit_run (M := prog) (self := .pushUV1) (next := .pushUV2) (k := .E)
      (xs := [false]) rfl v₀ S
  set S1 := update S .E (false :: S .E)
  have r2 := xfer_run (M := prog) (self := .pushUV2) (next := .pushUV3)
    (k := .V) (ps := [⟨.E, true⟩, ⟨.T2, ()⟩]) rfl (by simp [List.nodupKeys_cons]) (by decide) ()
    v v₀ S1 (by simp [S1, hV])
  set S2 := addU [⟨.E, true⟩, ⟨.T2, ()⟩] v (update S1 .V [])
  have r3 : Run prog 1 ⟨some .pushUV3, false, S2⟩
      ⟨some .pushUV4, false, update S2 .E (false :: S2 .E)⟩ := by
    simpa using emit_run (M := prog) (self := .pushUV3) (next := .pushUV4) (k := .E)
      (xs := [false]) rfl false S2
  set S3 := update S2 .E (false :: S2 .E)
  have r4 := xfer_run (M := prog) (self := .pushUV4) (next := .pushVU1)
    (k := .U) (ps := [⟨.E, true⟩, ⟨.T1, ()⟩]) rfl (by simp [List.nodupKeys_cons]) (by decide) ()
    u false S3 (by simp [S3, S2, S1, addU, hU])
  set S4 := addU [⟨.E, true⟩, ⟨.T1, ()⟩] u (update S3 .U [])
  have r5 : Run prog 1 ⟨some .pushVU1, false, S4⟩
      ⟨some .pushVU2, false, update S4 .E (false :: S4 .E)⟩ := by
    simpa using emit_run (M := prog) (self := .pushVU1) (next := .pushVU2) (k := .E)
      (xs := [false]) rfl false S4
  set S5 := update S4 .E (false :: S4 .E)
  have r6 := xfer_run (M := prog) (self := .pushVU2) (next := .pushVU3)
    (k := .T1) (ps := [⟨.E, true⟩]) rfl (by simp [List.nodupKeys_cons]) (by decide) ()
    u false S5 (by simp [S5, S4, S3, S2, S1, addU, hT1])
  set S6 := addU [⟨.E, true⟩] u (update S5 .T1 [])
  have r7 : Run prog 1 ⟨some .pushVU3, false, S6⟩
      ⟨some .pushVU4, false, update S6 .E (false :: S6 .E)⟩ := by
    simpa using emit_run (M := prog) (self := .pushVU3) (next := .pushVU4) (k := .E)
      (xs := [false]) rfl false S6
  set S7 := update S6 .E (false :: S6 .E)
  have r8 := xfer_run (M := prog) (self := .pushVU4) (next := .edLoop)
    (k := .T2) (ps := [⟨.E, true⟩]) rfl (by simp [List.nodupKeys_cons]) (by decide) ()
    v false S7 (by simp [S7, S6, S5, S4, S3, S2, S1, addU, hT2])
  set S8 := addU [⟨.E, true⟩] v (update S7 .T2 [])
  refine ⟨false, S8,
    (r1.trans (r2.trans (r3.trans (r4.trans (r5.trans (r6.trans (r7.trans r8))))))).of_eq
      (by omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [S8, S7, S6, S5, S4, S3, S2, S1, addU, List.dlookup, update_self,
      update_of_ne (show K.E ≠ K.T2 by decide), update_of_ne (show K.E ≠ K.T1 by decide),
      update_of_ne (show K.E ≠ K.U by decide), update_of_ne (show K.E ≠ K.V by decide),
      HamVerify.edgeBits_cons, HamVerify.edgeBits_nil, List.append_assoc, List.cons_append,
      List.nil_append, dite_true, Option.elim_some]
  · simp [S8, S7, S6, S5, S4, S3, S2, S1, addU]
  · simp [S8, S7, S6, S5, S4, S3, S2, S1, addU]
  · simp [S8, S7, S6, S5, S4, S3, S2, S1, addU]
  · simp [S8, S7, S6, S5, S4, S3, S2, S1, addU]
  · intro k hkE hkU hkV hk1 hk2
    have h1 : k ∉ ([⟨K.E, true⟩] : List (Σ k, Γ k)).keys := by simp [hkE]
    have h2 : k ∉ ([⟨K.E, true⟩, ⟨K.T1, ()⟩] : List (Σ k, Γ k)).keys := by simp [hkE, hk1]
    have h3 : k ∉ ([⟨K.E, true⟩, ⟨K.T2, ()⟩] : List (Σ k, Γ k)).keys := by simp [hkE, hk2]
    simp only [S8, S7, S6, S5, S4, S3, S2, S1,
      addU_of_not_mem h1, addU_of_not_mem h2, addU_of_not_mem h3,
      update_of_ne hkE, update_of_ne hkU, update_of_ne hkV, update_of_ne hk1, update_of_ne hk2]

private theorem edLoop_run (p₀ : ℕ) :
    ∀ (r : List Bool) (acc : List (ℕ × ℕ)) (v₀ : Bool) (S : ∀ k, List (Γ k)),
      S .X = r → S .P0 = cnt () p₀ → S .E = edgeBits acc →
      S .U = [] → S .V = [] → S .T1 = [] → S .T2 = [] →
      match decodeEs r with
      | some es =>
        if es.all (fun e => decide (e.1 < p₀ ∧ e.2 < p₀)) then
          ∃ v' S', RunLe prog (18 * r.length + 1)
            ⟨some .edLoop, v₀, S⟩ ⟨some (.triB1 ⟨0, by decide⟩), v', S'⟩ ∧
            S' .X = [] ∧ S' .P0 = cnt () p₀ ∧ S' .E = edgeBits (pushDirEdges es acc) ∧
            S' .U = [] ∧ S' .V = [] ∧ S' .T1 = [] ∧ S' .T2 = [] ∧
            ∀ k, k ≠ .X → k ≠ .E → k ≠ .P0 → k ≠ .U → k ≠ .V → k ≠ .T1 → k ≠ .T2 → S' k = S k
        else
          ∃ v' S', RunLe prog (18 * r.length + 1) ⟨some .edLoop, v₀, S⟩ ⟨some .bad, v', S'⟩ ∧
            ∀ k, k ≠ .X → k ≠ .E → k ≠ .P0 → k ≠ .U → k ≠ .V → k ≠ .T1 → k ≠ .T2 → S' k = S k
      | none =>
        ∃ v' S', RunLe prog (18 * r.length + 1) ⟨some .edLoop, v₀, S⟩ ⟨some .bad, v', S'⟩ ∧
          ∀ k, k ≠ .X → k ≠ .E → k ≠ .P0 → k ≠ .U → k ≠ .V → k ≠ .T1 → k ≠ .T2 → S' k = S k := by
  intro r
  induction hlen : r.length using Nat.strong_induction_on generalizing r with
  | ind m ih =>
    subst hlen
    intro acc v₀ S hX hP0 hE hU hV hT1 hT2
    by_cases hnil : r = []
    · subst hnil
      rw [decodeEs_nil]
      simp only [List.all_nil, ite_true]
      have hstep : TM2.stepAux (prog .edLoop) v₀ S = ⟨some (.triB1 ⟨0, by decide⟩), true, S⟩ := by
        simp [prog, TM2.stepAux, hX]
      exact ⟨true, S, (Run.single hstep).le (by omega), hX, hP0, hE, hU, hV, hT1, hT2,
        fun _ _ _ _ _ _ _ _ => rfl⟩
    · have hstep0 : TM2.stepAux (prog .edLoop) v₀ S = ⟨some .rdU, false, S⟩ := by
        cases r with
        | nil => exact absurd rfl hnil
        | cons b bs => simp [prog, TM2.stepAux, hX]
      have r0 : Run prog 1 ⟨some .edLoop, v₀, S⟩ ⟨some .rdU, false, S⟩ := Run.single hstep0
      have hrU := readU_run (c := .U) (u := ()) (self := .rdU) (next := .rdV)
        (by decide) rfl r false S hX
      cases h1 : readUnaryLength r with
      | none =>
        rw [decodeEs_of_none hnil h1]
        rw [h1] at hrU
        obtain ⟨v', S', hrun, hfr⟩ := hrU
        have hpos : 0 < r.length := List.length_pos_of_ne_nil hnil
        exact ⟨v', S', (r0.trans hrun).le (by omega),
          fun k hkX _ _ hkU _ _ _ => hfr k hkX hkU⟩
      | some p1 =>
        obtain ⟨u, r1⟩ := p1
        rw [h1] at hrU
        obtain ⟨v1, S1, hr1, hX1, hU1, hfr1⟩ := hrU
        have hU1' : S1 .U = cnt () u := by rw [hU1, hU, List.append_nil]
        have hrV := readU_run (c := .V) (u := ()) (self := .rdV) (next := .cmpUP0)
          (by decide) rfl r1 v1 S1 hX1
        cases h2 : readUnaryLength r1 with
        | none =>
          rw [decodeEs_of_some_none h1 h2]
          rw [h2] at hrV
          obtain ⟨v', S', hrun, hfr⟩ := hrV
          have hlen1 : u + 1 + r1.length = r.length := by
            have := (readUnaryLength_eq_some_iff r u r1).1 h1
            rw [this]; simp; omega
          refine ⟨v', S', (r0.trans (hr1.trans hrun)).le (by omega),
            fun k hkX _ _ hkU hkV _ _ => (hfr k hkX hkV).trans (hfr1 k hkX hkU)⟩
        | some p2 =>
          obtain ⟨w, r2⟩ := p2
          rw [h2] at hrV
          obtain ⟨v2, S2, hr2, hX2, hV2, hfr2⟩ := hrV
          have hV2' : S2 .V = cnt () w := by
            rw [hV2, hfr1 .V (by decide) (by decide), hV, List.append_nil]
          have hU2 : S2 .U = cnt () u := (hfr2 .U (by decide) (by decide)).trans hU1'
          have hP02 : S2 .P0 = cnt () p₀ :=
            ((hfr2 .P0 (by decide) (by decide)).trans (hfr1 .P0 (by decide) (by decide))).trans hP0
          have hE2 : S2 .E = edgeBits acc :=
            ((hfr2 .E (by decide) (by decide)).trans (hfr1 .E (by decide) (by decide))).trans hE
          have hT12 : S2 .T1 = [] :=
            ((hfr2 .T1 (by decide) (by decide)).trans (hfr1 .T1 (by decide) (by decide))).trans hT1
          have hT22 : S2 .T2 = [] :=
            ((hfr2 .T2 (by decide) (by decide)).trans (hfr1 .T2 (by decide) (by decide))).trans hT2
          have hlen2 : u + w + 2 + r2.length = r.length := by
            have e1 := (readUnaryLength_eq_some_iff r u r1).1 h1
            have e2 := (readUnaryLength_eq_some_iff r1 w r2).1 h2
            rw [e1, e2]; simp; omega
          have hcmpU := cmp_run (M := prog) (a := .U) (b := .P0) (ta := .T1) (tb := .T2)
            (ua := ()) (ub := ()) (uta := ()) (utb := ())
            (self := .cmpUP0) (r := .rUP0_1) (rB := .rUP0_2)
            (out := fun o => if o = .lt then .cmpVP0 else .bad)
            rfl (fun _ => rfl) (fun _ => rfl)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            u p₀ v2 S2 hU2 hP02 hT12 hT22
          rw [decodeEs_of_some_some h1 h2]
          by_cases hu : u < p₀
          · have hcu : compare u p₀ = .lt := Nat.compare_eq_lt.2 hu
            rw [hcu, ite_eq_left rfl] at hcmpU
            have hcmpV := cmp_run (M := prog) (a := .V) (b := .P0) (ta := .T1) (tb := .T2)
              (ua := ()) (ub := ()) (uta := ()) (utb := ())
              (self := .cmpVP0) (r := .rVP0_1) (rB := .rVP0_2)
              (out := fun o => if o = .lt then .cmpUV else .bad)
              rfl (fun _ => rfl) (fun _ => rfl)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              w p₀ false S2 hV2' hP02 hT12 hT22
            by_cases hw : w < p₀
            · have hcw : compare w p₀ = .lt := Nat.compare_eq_lt.2 hw
              rw [hcw, ite_eq_left rfl] at hcmpV
              have hcmpUV := cmp_run (M := prog) (a := .U) (b := .V) (ta := .T1) (tb := .T2)
                (ua := ()) (ub := ()) (uta := ()) (utb := ())
                (self := .cmpUV) (r := .rUV_1) (rB := .rUV_2)
                (out := fun o => if o = .eq then .drU else .pushUV1)
                rfl (fun _ => rfl) (fun _ => rfl)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                u w false S2 hU2 hV2' hT12 hT22
              have hstep_edge : ∃ v3 S3, RunLe prog (2 * u + 2 * w + 8)
                  ⟨some (if compare u w = .eq then .drU else .pushUV1), false, S2⟩
                  ⟨some .edLoop, v3, S3⟩ ∧
                  S3 .X = r2 ∧ S3 .P0 = cnt () p₀ ∧
                  S3 .E = edgeBits (if u = w then acc else (w, u) :: (u, w) :: acc) ∧
                  S3 .U = [] ∧ S3 .V = [] ∧ S3 .T1 = [] ∧ S3 .T2 = [] ∧
                  ∀ k, k ≠ .E → k ≠ .U → k ≠ .V → k ≠ .T1 → k ≠ .T2 → S3 k = S2 k := by
                by_cases huw : u = w
                · have hce : compare u w = .eq := Nat.compare_eq_eq.2 huw
                  rw [ite_eq_left hce, ite_eq_left huw]
                  have hd1 := xfer_run (M := prog) (self := .drU) (next := .drV)
                    (k := .U) (ps := []) rfl List.nodupKeys_nil (by decide) () u false S2 hU2
                  have hd2 := xfer_run (M := prog) (self := .drV) (next := .edLoop)
                    (k := .V) (ps := []) rfl List.nodupKeys_nil (by decide) () w false
                    (update S2 .U []) (by simp [hV2'])
                  refine ⟨false, update (update S2 .U []) .V [],
                    (hd1.trans hd2).le (by omega),
                    by simp [hX2], by simp [hP02], by simp [hE2],
                    by simp, by simp, by simp [hT12], by simp [hT22],
                    fun k _ hkU hkV _ _ => by simp [update_of_ne hkV, update_of_ne hkU]⟩
                · have hne : compare u w ≠ .eq := fun h => huw (Nat.compare_eq_eq.1 h)
                  rw [ite_eq_right hne, ite_eq_right huw]
                  obtain ⟨v3, S3, hp3, hE3, hU3, hV3, hT13, hT23, hfr3⟩ :=
                    pushPair_run u w false S2 hU2 hV2' hT12 hT22
                  have hE3' : S3 .E = edgeBits ((w, u) :: (u, w) :: acc) := by
                    rw [hE3, hE2]
                    simp [edgeBits, List.append_assoc]
                  exact ⟨v3, S3, hp3.le le_rfl,
                    (hfr3 .X (by decide) (by decide) (by decide) (by decide) (by decide)).trans hX2,
                    (hfr3 .P0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                      hP02,
                    hE3', hU3, hV3, hT13, hT23, hfr3⟩
              obtain ⟨v3, S3, hst3, hX3, hP03, hE3, hU3, hV3, hT13, hT23, hfr3⟩ := hstep_edge
              have hpre : RunLe prog (18 * (u + w + 2)) ⟨some .edLoop, v₀, S⟩
                  ⟨some .edLoop, v3, S3⟩ := by
                have h123 : Run prog (1 + (u + 1) + (w + 1) +
                    (3 * min u p₀ + 3 + (if u = p₀ then 0 else 1)) +
                    (3 * min w p₀ + 3 + (if w = p₀ then 0 else 1)) +
                    (3 * min u w + 3 + (if u = w then 0 else 1)))
                    ⟨some .edLoop, v₀, S⟩
                    ⟨some (if compare u w = .eq then .drU else .pushUV1), false, S2⟩ :=
                  (((((r0.trans hr1).trans hr2).trans hcmpU).trans hcmpV).trans hcmpUV).of_eq
                    (by omega)
                exact ((h123.le le_rfl).trans hst3).mono (by split_ifs <;> omega)
              have hfr_all : ∀ k, k ≠ .X → k ≠ .E → k ≠ .P0 → k ≠ .U → k ≠ .V →
                  k ≠ .T1 → k ≠ .T2 → S3 k = S k := by
                intro k hkX hkE _ hkU hkV hk1 hk2
                exact (hfr3 k hkE hkU hkV hk1 hk2).trans
                  ((hfr2 k hkX hkV).trans (hfr1 k hkX hkU))
              have hrec := ih r2.length (by omega) r2 rfl
                (if u = w then acc else (w, u) :: (u, w) :: acc) v3 S3
                hX3 hP03 hE3 hU3 hV3 hT13 hT23
              cases hd : decodeEs r2 with
              | none =>
                rw [hd] at hrec
                simp only [Option.map_none]
                obtain ⟨v', S', hrun, hfr⟩ := hrec
                exact ⟨v', S', (hpre.trans hrun).mono (by omega),
                  fun k hkX hkE hkP hkU hkV hk1 hk2 =>
                    (hfr k hkX hkE hkP hkU hkV hk1 hk2).trans
                      (hfr_all k hkX hkE hkP hkU hkV hk1 hk2)⟩
              | some es' =>
                rw [hd] at hrec
                have hdec : decide (u < p₀ ∧ w < p₀) = true := decide_eq_true ⟨hu, hw⟩
                simp only [Option.map_some, List.all_cons, hdec, Bool.true_and, pushDirEdges]
                by_cases hall : es'.all (fun e => decide (e.1 < p₀ ∧ e.2 < p₀)) = true
                · simp only [hall, ite_true] at hrec ⊢
                  obtain ⟨v', S', hrun, hX', hP0', hE', hU', hV', hT1', hT2', hfr⟩ := hrec
                  exact ⟨v', S', (hpre.trans hrun).mono (by omega),
                    hX', hP0', hE', hU', hV', hT1', hT2',
                    fun k hkX hkE hkP hkU hkV hk1 hk2 =>
                      (hfr k hkX hkE hkP hkU hkV hk1 hk2).trans
                        (hfr_all k hkX hkE hkP hkU hkV hk1 hk2)⟩
                · simp only [Bool.not_eq_true] at hall
                  simp only [hall, Bool.false_eq_true, ite_false] at hrec ⊢
                  obtain ⟨v', S', hrun, hfr⟩ := hrec
                  exact ⟨v', S', (hpre.trans hrun).mono (by omega),
                    fun k hkX hkE hkP hkU hkV hk1 hk2 =>
                      (hfr k hkX hkE hkP hkU hkV hk1 hk2).trans
                        (hfr_all k hkX hkE hkP hkU hkV hk1 hk2)⟩
            · have hne : compare w p₀ ≠ .lt := fun h => hw (Nat.compare_eq_lt.1 h)
              rw [ite_eq_right hne] at hcmpV
              have hbad : RunLe prog (18 * r.length + 1) ⟨some .edLoop, v₀, S⟩
                  ⟨some .bad, false, S2⟩ :=
                (((((r0.trans hr1).trans hr2).trans hcmpU).trans hcmpV).le
                  (by split_ifs <;> omega))
              have hfr_bad : ∀ k, k ≠ .X → k ≠ .E → k ≠ .P0 → k ≠ .U → k ≠ .V →
                  k ≠ .T1 → k ≠ .T2 → S2 k = S k :=
                fun k hkX _ _ hkU hkV _ _ => (hfr2 k hkX hkV).trans (hfr1 k hkX hkU)
              cases decodeEs r2 with
              | none => exact ⟨false, S2, hbad, hfr_bad⟩
              | some es' =>
                have hnot : ¬ (u < p₀ ∧ w < p₀) := fun h => hw h.2
                simp only [Option.map_some, List.all_cons, decide_eq_false hnot, Bool.false_and,
                  Bool.false_eq_true, ite_false]
                exact ⟨false, S2, hbad, hfr_bad⟩
          · have hne : compare u p₀ ≠ .lt := fun h => hu (Nat.compare_eq_lt.1 h)
            rw [ite_eq_right hne] at hcmpU
            have hbad : RunLe prog (18 * r.length + 1) ⟨some .edLoop, v₀, S⟩
                ⟨some .bad, false, S2⟩ :=
              ((((r0.trans hr1).trans hr2).trans hcmpU).le (by split_ifs <;> omega))
            have hfr_bad : ∀ k, k ≠ .X → k ≠ .E → k ≠ .P0 → k ≠ .U → k ≠ .V →
                k ≠ .T1 → k ≠ .T2 → S2 k = S k :=
              fun k hkX _ _ hkU hkV _ _ => (hfr2 k hkX hkV).trans (hfr1 k hkX hkU)
            cases decodeEs r2 with
            | none => exact ⟨false, S2, hbad, hfr_bad⟩
            | some es' =>
              have hnot : ¬ (u < p₀ ∧ w < p₀) := fun h => hu h.1
              simp only [Option.map_some, List.all_cons, decide_eq_false hnot, Bool.false_and,
                Bool.false_eq_true, ite_false]
              exact ⟨false, S2, hbad, hfr_bad⟩

private theorem triOne_run (i : Fin 6) (p₀ : ℕ) (v₀ : Bool) (S : ∀ k, List (Γ k))
    (hP0 : S .P0 = cnt () p₀) (hT1 : S .T1 = []) :
    ∃ S', Run prog (2 * p₀ + 4) ⟨some (.triB1 i), v₀, S⟩ ⟨some (triNext i), false, S'⟩ ∧
      S' .E = edgeBits [(p₀ + (triOffset i).1, p₀ + (triOffset i).2)] ++ S .E ∧
      S' .P0 = cnt () p₀ ∧ S' .T1 = [] ∧
      ∀ k, k ≠ .E → k ≠ .P0 → k ≠ .T1 → S' k = S k := by
  have r1 := emitR_run (M := prog) (self := .triB1 i) (next := .triB2 i) (k := .E)
    (ys := List.replicate (triOffset i).2 true ++ [false]) rfl v₀ S
  set S1 := update S .E ((List.replicate (triOffset i).2 true ++ [false]) ++ S .E)
  have r2 := xfer_run (M := prog) (self := .triB2 i) (next := .triA1 i)
    (k := .P0) (ps := [⟨.E, true⟩, ⟨.T1, ()⟩]) rfl (by simp [List.nodupKeys_cons]) (by decide) ()
    p₀ v₀ S1 (by simp [S1, hP0])
  set S2 := addU [⟨.E, true⟩, ⟨.T1, ()⟩] p₀ (update S1 .P0 [])
  have r3 := emitR_run (M := prog) (self := .triA1 i) (next := .triA2 i) (k := .E)
    (ys := List.replicate (triOffset i).1 true ++ [false]) rfl false S2
  set S3 := update S2 .E ((List.replicate (triOffset i).1 true ++ [false]) ++ S2 .E)
  have r4 := xfer_run (M := prog) (self := .triA2 i) (next := triNext i)
    (k := .T1) (ps := [⟨.E, true⟩, ⟨.P0, ()⟩]) rfl (by simp [List.nodupKeys_cons]) (by decide) ()
    p₀ false S3 (by simp [S3, S2, S1, addU, hT1])
  set S4 := addU [⟨.E, true⟩, ⟨.P0, ()⟩] p₀ (update S3 .T1 [])
  refine ⟨S4, (r1.trans (r2.trans (r3.trans r4))).of_eq (by omega), ?_, ?_, ?_, ?_⟩
  · simp only [S4, S3, S2, S1, addU, List.dlookup, update_self,
      update_of_ne (show K.E ≠ K.T1 by decide), update_of_ne (show K.E ≠ K.P0 by decide),
      HamVerify.edgeBits_cons, HamVerify.edgeBits_nil, cnt, List.append_assoc, List.cons_append,
      List.nil_append, List.replicate_add, dite_true, Option.elim_some]
  · simp [S4, S3, S2, S1, addU]
  · simp [S4, S3, S2, S1, addU]
  · intro k hkE hkP hk1
    have h1 : k ∉ ([⟨K.E, true⟩, ⟨K.P0, ()⟩] : List (Σ k, Γ k)).keys := by simp [hkE, hkP]
    have h2 : k ∉ ([⟨K.E, true⟩, ⟨K.T1, ()⟩] : List (Σ k, Γ k)).keys := by simp [hkE, hk1]
    simp only [S4, S3, S2, S1, addU_of_not_mem h1, addU_of_not_mem h2,
      update_of_ne hkE, update_of_ne hkP, update_of_ne hk1]

private theorem addTri_run (p₀ : ℕ) (es : List (ℕ × ℕ)) (v₀ : Bool) (S : ∀ k, List (Γ k))
    (hP0 : S .P0 = cnt () p₀) (hE : S .E = edgeBits (pushDirEdges es [])) (hT1 : S .T1 = []) :
    ∃ S', Run prog (12 * p₀ + 24) ⟨some (.triB1 ⟨0, by decide⟩), v₀, S⟩ ⟨some .add3, false, S'⟩ ∧
      S' .E = edgeBits (machineEdges p₀ es) ∧ S' .P0 = cnt () p₀ ∧ S' .T1 = [] ∧
      ∀ k, k ≠ .E → k ≠ .P0 → k ≠ .T1 → S' k = S k := by
  obtain ⟨S1, r1, hE1, hP1, hT1, hfr1⟩ := triOne_run ⟨0, by decide⟩ p₀ v₀ S hP0 hT1
  obtain ⟨S2, r2, hE2, hP2, hT2, hfr2⟩ := triOne_run ⟨1, by decide⟩ p₀ false S1 hP1 hT1
  obtain ⟨S3, r3, hE3, hP3, hT3, hfr3⟩ := triOne_run ⟨2, by decide⟩ p₀ false S2 hP2 hT2
  obtain ⟨S4, r4, hE4, hP4, hT4, hfr4⟩ := triOne_run ⟨3, by decide⟩ p₀ false S3 hP3 hT3
  obtain ⟨S5, r5, hE5, hP5, hT5, hfr5⟩ := triOne_run ⟨4, by decide⟩ p₀ false S4 hP4 hT4
  obtain ⟨S6, r6, hE6, hP6, hT6, hfr6⟩ := triOne_run ⟨5, by decide⟩ p₀ false S5 hP5 hT5
  refine ⟨S6, (r1.trans (r2.trans (r3.trans (r4.trans (r5.trans r6))))).of_eq (by omega),
    ?_, hP6, hT6, ?_⟩
  · rw [hE6, hE5, hE4, hE3, hE2, hE1, hE]
    simp only [machineEdges, triEdges, triOffset, edgeBits, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, Nat.add_zero]
  · intro k hkE hkP hk1
    exact (hfr6 k hkE hkP hk1).trans ((hfr5 k hkE hkP hk1).trans
      ((hfr4 k hkE hkP hk1).trans ((hfr3 k hkE hkP hk1).trans
        ((hfr2 k hkE hkP hk1).trans (hfr1 k hkE hkP hk1)))))

/-! ### Phase 2: counter scaling and threshold emission -/

private theorem scaleP_run :
    ∀ (m : ℕ) (v₀ : Bool) (S : ∀ k, List (Γ k)), S .P0 = cnt () m →
      Run prog (m + 1) ⟨some .scaleP, v₀, S⟩
        ⟨some .emitL1, false,
          update (update (update (update S .P0 []) .I (cnt () (16 * m) ++ S .I))
            .J (cnt () (16 * m) ++ S .J)) .D (cnt () (8 * m) ++ S .D)⟩ := by
  intro m
  induction m with
  | zero =>
    intro v₀ S hP0
    have hstep : TM2.stepAux (prog .scaleP) v₀ S = ⟨some .emitL1, false, update S .P0 []⟩ := by
      simp [prog, TM2.stepAux, hP0]
    have heq : update (update (update (update S .P0 []) .I (cnt () (16 * 0) ++ S .I))
        .J (cnt () (16 * 0) ++ S .J)) .D (cnt () (8 * 0) ++ S .D) = update S .P0 [] := by
      funext k
      cases k <;> simp
    rw [heq]
    exact Run.single hstep
  | succ m ih =>
    intro v₀ S hP0
    set S1 := update (update (update (update S .P0 (cnt () m)) .I (cnt () 16 ++ S .I))
      .J (cnt () 16 ++ S .J)) .D (cnt () 8 ++ S .D)
    have hrev16 : (cnt () 16).reverse = cnt () 16 := rfl
    have hrev8 : (cnt () 8).reverse = cnt () 8 := rfl
    have hstep : TM2.stepAux (prog .scaleP) v₀ S = ⟨some .scaleP, true, S1⟩ := by
      simp only [prog, TM2.stepAux, hP0, cnt_succ, List.head?_cons, Option.isSome_some,
        List.tail_cons, id_eq, Bool.cond_true, stepAux_pushList,
        update_of_ne (show K.I ≠ K.P0 by decide),
        update_of_ne (show K.J ≠ K.I by decide), update_of_ne (show K.J ≠ K.P0 by decide),
        update_of_ne (show K.D ≠ K.J by decide), update_of_ne (show K.D ≠ K.I by decide),
        update_of_ne (show K.D ≠ K.P0 by decide), S1]
      rfl
    have hrec := ih true S1 (by simp [S1])
    have heq : update (update (update (update S1 .P0 []) .I (cnt () (16 * m) ++ S1 .I))
        .J (cnt () (16 * m) ++ S1 .J)) .D (cnt () (8 * m) ++ S1 .D) =
        update (update (update (update S .P0 []) .I (cnt () (16 * (m + 1)) ++ S .I))
        .J (cnt () (16 * (m + 1)) ++ S .J)) .D (cnt () (8 * (m + 1)) ++ S .D) := by
      funext k
      cases k with
      | I =>
        simp only [S1, update_self, update_of_ne (show K.I ≠ K.D by decide),
          update_of_ne (show K.I ≠ K.J by decide), ← List.append_assoc, cnt_add]
        exact congrArg (· ++ S .I) (congrArg (cnt ()) (by omega))
      | J =>
        simp only [S1, update_self, update_of_ne (show K.J ≠ K.D by decide),
          ← List.append_assoc, cnt_add]
        exact congrArg (· ++ S .J) (congrArg (cnt ()) (by omega))
      | D =>
        simp only [S1, update_self, ← List.append_assoc, cnt_add]
        exact congrArg (· ++ S .D) (congrArg (cnt ()) (by omega))
      | _ => simp [S1]
    rw [heq] at hrec
    exact ((Run.single hstep).trans hrec).of_eq (by omega)

private theorem phase2_run (p₀ : ℕ) (v₀ : Bool) (S : ∀ k, List (Γ k))
    (hP0 : S .P0 = cnt () p₀) (hI : S .I = []) (hJ : S .J = []) (hD : S .D = [])
    (hO : S (.un .O) = []) :
    ∃ S', Run prog (9 * (p₀ + 3) + 5) ⟨some .add3, v₀, S⟩ ⟨some .outerHead, false, S'⟩ ∧
      S' .I = cnt () (numSpecies p₀) ∧ S' .J = cnt () (numSpecies p₀) ∧ S' .D = [] ∧
      S' .P0 = [] ∧
      S' (.un .O) = [false, true, true, false] ++ List.replicate (distBound p₀) false ++ [true] ∧
      ∀ k, k ≠ .P0 → k ≠ .I → k ≠ .J → k ≠ .D → k ≠ .un .O → S' k = S k := by
  have r1 : Run prog 1 ⟨some .add3, v₀, S⟩
      ⟨some .scaleP, v₀, update S .P0 (cnt () (p₀ + 3))⟩ := by
    have h := emit_run (M := prog) (self := .add3) (next := .scaleP) (k := .P0)
      (xs := [(), (), ()]) rfl v₀ S
    have hrev : [(), (), ()].reverse ++ S .P0 = cnt () (p₀ + 3) := by
      rw [hP0]; simp [cnt, show p₀ + 3 = 3 + p₀ by omega, List.replicate_add]
    rw [← hrev]
    exact h
  set S1 := update S .P0 (cnt () (p₀ + 3))
  have r2 := scaleP_run (p₀ + 3) v₀ S1 (by simp [S1])
  set S2 := update (update (update (update S1 .P0 []) .I (cnt () (16 * (p₀ + 3)) ++ S1 .I))
    .J (cnt () (16 * (p₀ + 3)) ++ S1 .J)) .D (cnt () (8 * (p₀ + 3)) ++ S1 .D)
  have r3 := emitR_run (M := prog) (self := .emitL1) (next := .emitL2) (k := .un .O)
    (ys := [true]) rfl false S2
  set S3 := update S2 (.un .O) ([true] ++ S2 (.un .O))
  have r4 := xferE_run (M := prog) (self := .emitL2) (next := .emitL3)
    (k := .D) (o := .un .O) (ys := [false]) rfl (by decide) () (8 * (p₀ + 3)) false S3
    (by simp [S3, S2, S1, hD])
  set S4 := update (update S3 .D []) (.un .O) (rep [false] (8 * (p₀ + 3)) ++ S3 (.un .O))
  have r5 := emitR_run (M := prog) (self := .emitL3) (next := .outerHead) (k := .un .O)
    (ys := [false, true, true, false]) rfl false S4
  set S5 := update S4 (.un .O) ([false, true, true, false] ++ S4 (.un .O))
  have hrep : ∀ m, rep [false] m = List.replicate m false := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => rw [rep_succ, List.replicate_succ, ih]; rfl
  refine ⟨S5, (r1.trans (r2.trans (r3.trans (r4.trans r5)))).of_eq (by omega),
    by simp [S5, S4, S3, S2, S1, hI, numSpecies],
    by simp [S5, S4, S3, S2, S1, hJ, numSpecies],
    by simp [S5, S4, S3, S2, S1],
    by simp [S5, S4, S3, S2, S1], ?_, ?_⟩
  · simp [S5, S4, S3, S2, S1, hO, hrep, distBound]
  · intro k hkP hkI hkJ hkD hkO
    simp [S5, S4, S3, S2, S1, update_of_ne hkP, update_of_ne hkI, update_of_ne hkJ,
      update_of_ne hkD, update_of_ne hkO]

/-! ### Phase 3: matrix emission via nested `forLoop_le` -/

private theorem scRead_run {c : K} {u_c : Γ c} {self next : Lab}
    (hcE : c ≠ .E) (hcE' : c ≠ .E')
    (hp : prog self = (.pop .E (fun _ o => o.getD false) <| .branch id
      (.push .E' (fun _ => true) <| .push c (fun _ => u_c) <| .goto fun _ => self)
      (.push .E' (fun _ => false) <| .goto fun _ => next))) :
    ∀ (u : ℕ) (r : List Bool) (v : Bool) (S : ∀ k, List (Γ k)),
      S .E = List.replicate u true ++ false :: r →
      ∃ v' S', Run prog (u + 1) ⟨some self, v, S⟩ ⟨some next, v', S'⟩ ∧
        S' .E = r ∧ S' .E' = (false :: List.replicate u true) ++ S .E' ∧
        S' c = cnt u_c u ++ S c ∧ ∀ k, k ≠ .E → k ≠ .E' → k ≠ c → S' k = S k := by
  intro u
  induction u with
  | zero =>
    intro r v S hE
    have hstep : TM2.stepAux (prog self) v S =
        ⟨some next, false, update (update S .E r) .E' (false :: S .E')⟩ := by
      simp [hp, TM2.stepAux, hE]
    refine ⟨false, update (update S .E r) .E' (false :: S .E'), Run.single hstep,
      by simp, by simp, by simp [update_of_ne hcE', update_of_ne hcE],
      fun k hkE hkE' _ => by simp [update_of_ne hkE', update_of_ne hkE]⟩
  | succ u ih =>
    intro r v S hE
    let S1 := update (update (update S .E (List.replicate u true ++ false :: r))
      .E' (true :: S .E')) c (u_c :: S c)
    have hstep : TM2.stepAux (prog self) v S = ⟨some self, true, S1⟩ := by
      simp only [hp, TM2.stepAux, hE, List.replicate_succ, List.cons_append, List.head?_cons,
        Option.getD_some, List.tail_cons, id_eq, Bool.cond_true,
        update_of_ne (show K.E' ≠ K.E by decide), update_of_ne hcE', update_of_ne hcE, S1]
    have hE1 : S1 .E = List.replicate u true ++ false :: r := by
      simp [S1, update_of_ne hcE.symm]
    obtain ⟨v', S', hrun, hE', hE'', hc', hfr⟩ := ih r true S1 hE1
    refine ⟨v', S', ((Run.single hstep).trans hrun).of_eq (by omega), hE', ?_, ?_,
      fun k hkE hkE' hkc => ?_⟩
    · rw [hE'']
      simp only [S1, update_of_ne hcE'.symm, update_self]
      have hrep : List.replicate u true ++ [true] = List.replicate (u + 1) true :=
        (List.replicate_succ' (n := u) (a := true)).symm
      calc false :: List.replicate u true ++ (true :: S .E')
          = false :: ((List.replicate u true ++ [true]) ++ S .E') := by simp
        _ = (false :: List.replicate (u + 1) true) ++ S .E' := by rw [hrep]; rfl
    · rw [hc']
      simp only [S1, update_self]
      have hshift : cnt u_c u ++ [u_c] = u_c :: cnt u_c u :=
        (List.replicate_succ' (n := u) (a := u_c)).symm.trans
          (List.replicate_succ (n := u) (a := u_c))
      calc cnt u_c u ++ (u_c :: S c)
          = (cnt u_c u ++ [u_c]) ++ S c := by simp
        _ = cnt u_c (u + 1) ++ S c := by rw [hshift]; rfl
    · rw [hfr k hkE hkE' hkc]
      simp [S1, update_of_ne hkc, update_of_ne hkE', update_of_ne hkE]

private theorem scan_run (i j : ℕ) :
    ∀ (es : List (ℕ × ℕ)) (f : Bool) (v₀ : Bool) (S : ∀ k, List (Γ k)),
      S .E = edgeBits es → S .I = cnt () i → S .J = cnt () j →
      S .U = [] → S .V = [] → S .T1 = [] → S .T2 = [] →
      ∃ v' S', RunLe prog (8 * (edgeBits es).length + 1)
        ⟨some (.scan f), v₀, S⟩ ⟨some (.restoreE (f || decide ((i, j) ∈ es))), v', S'⟩ ∧
        S' .E = [] ∧ S' .E' = (edgeBits es).reverse ++ S .E' ∧
        S' .I = cnt () i ∧ S' .J = cnt () j ∧
        S' .U = [] ∧ S' .V = [] ∧ S' .T1 = [] ∧ S' .T2 = [] ∧
        ∀ k, k ≠ .E → k ≠ .E' → k ≠ .I → k ≠ .J → k ≠ .U → k ≠ .V → k ≠ .T1 → k ≠ .T2 →
          S' k = S k := by
  intro es
  induction es with
  | nil =>
    intro f v₀ S hE hI hJ hU hV hT1 hT2
    have hE0 : S .E = [] := hE
    have hstep : TM2.stepAux (prog (.scan f)) v₀ S = ⟨some (.restoreE f), true, S⟩ := by
      simp [prog, TM2.stepAux, hE0]
    refine ⟨true, S, ?_, hE0, by simp [edgeBits], hI, hJ, hU, hV, hT1, hT2,
      fun _ _ _ _ _ _ _ _ _ => rfl⟩
    have hres : (f || decide ((i, j) ∈ ([] : List (ℕ × ℕ)))) = f := by simp
    rw [hres]
    exact (Run.single hstep).le (by simp [edgeBits])
  | cons e es ih =>
    obtain ⟨u, w⟩ := e
    intro f v₀ S hE hI hJ hU hV hT1 hT2
    have hE' :
        S .E = List.replicate u true ++ false ::
          (List.replicate w true ++ false :: edgeBits es) := by
      rw [hE, HamVerify.edgeBits_cons]
    have hne : S .E ≠ [] := by
      rw [hE']; cases u <;> simp
    have hstep0 : TM2.stepAux (prog (.scan f)) v₀ S = ⟨some (.scU f), false, S⟩ := by
      cases h : S .E with
      | nil => exact absurd h hne
      | cons b bs => simp [prog, TM2.stepAux, h]
    have r0 : Run prog 1 ⟨some (.scan f), v₀, S⟩ ⟨some (.scU f), false, S⟩ := Run.single hstep0
    obtain ⟨v1, S1, hr1, hE1, hE'1, hU1, hfr1⟩ :=
      scRead_run (c := .U) (u_c := ()) (self := .scU f) (next := .scV f) (by decide) (by decide) rfl
        u (List.replicate w true ++ false :: edgeBits es) false S hE'
    have hU1' : S1 .U = cnt () u := by rw [hU1, hU, List.append_nil]
    obtain ⟨v2, S2, hr2, hE2, hE'2, hV2, hfr2⟩ :=
      scRead_run (c := .V) (u_c := ()) (self := .scV f) (next := .scCmpU f) (by decide) (by decide)
        rfl w (edgeBits es) v1 S1 hE1
    have hV2' : S2 .V = cnt () w := by
      rw [hV2, hfr1 .V (by decide) (by decide) (by decide), hV, List.append_nil]
    have hU2 : S2 .U = cnt () u := (hfr2 .U (by decide) (by decide) (by decide)).trans hU1'
    have hI2 : S2 .I = cnt () i :=
      ((hfr2 .I (by decide) (by decide) (by decide)).trans
        (hfr1 .I (by decide) (by decide) (by decide))).trans hI
    have hJ2 : S2 .J = cnt () j :=
      ((hfr2 .J (by decide) (by decide) (by decide)).trans
        (hfr1 .J (by decide) (by decide) (by decide))).trans hJ
    have hT12 : S2 .T1 = [] :=
      ((hfr2 .T1 (by decide) (by decide) (by decide)).trans
        (hfr1 .T1 (by decide) (by decide) (by decide))).trans hT1
    have hT22 : S2 .T2 = [] :=
      ((hfr2 .T2 (by decide) (by decide) (by decide)).trans
        (hfr1 .T2 (by decide) (by decide) (by decide))).trans hT2
    have hcmpU := cmp_run (M := prog) (a := .U) (b := .I) (ta := .T1) (tb := .T2)
      (ua := ()) (ub := ()) (uta := ()) (utb := ())
      (self := .scCmpU f) (r := .scRU1 f) (rB := .scRU2 f)
      (out := fun o => if o = .eq then .scCmpV f else .scDrainU f)
      rfl (fun _ => rfl) (fun _ => rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      u i v2 S2 hU2 hI2 hT12 hT22
    let f' : Bool := f || decide ((i, j) = (u, w))
    have hcmpAll : ∃ v3, RunLe prog (3 * u + 3 * w + 8)
        ⟨some (.scCmpU f), v2, S2⟩ ⟨some (.scDrainU f'), v3, S2⟩ := by
      have hminU : min u i ≤ u := Nat.min_le_left u i
      by_cases hui : u = i
      · have hceq : compare u i = .eq := Nat.compare_eq_eq.2 hui
        rw [hceq, ite_eq_left rfl] at hcmpU
        have hcmpV := cmp_run (M := prog) (a := .V) (b := .J) (ta := .T1) (tb := .T2)
          (ua := ()) (ub := ()) (uta := ()) (utb := ())
          (self := .scCmpV f) (r := .scRV1 f) (rB := .scRV2 f)
          (out := fun o => .scDrainU (f || (o == .eq)))
          rfl (fun _ => rfl) (fun _ => rfl)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          w j false S2 hV2' hJ2 hT12 hT22
        have hminV : min w j ≤ w := Nat.min_le_left w j
        have hfeq : (f || (compare w j == .eq)) = f' := by
          dsimp only [f']
          by_cases hwj : w = j
          · simp [hui, hwj]
          · have hne : compare w j ≠ .eq := fun h => hwj (Nat.compare_eq_eq.1 h)
            have hne' : (i, j) ≠ (u, w) := fun h => hwj (Prod.mk.inj h).2.symm
            simp [beq_false_of_ne hne, hne']
        rw [hfeq] at hcmpV
        exact ⟨false, (hcmpU.trans hcmpV).le (by split_ifs <;> omega)⟩
      · have hne : compare u i ≠ .eq := fun h => hui (Nat.compare_eq_eq.1 h)
        rw [ite_eq_right hne] at hcmpU
        have hfeq : f = f' := by
          dsimp only [f']
          have hne' : (i, j) ≠ (u, w) := fun h => hui (Prod.mk.inj h).1.symm
          simp [hne']
        have hbd : 3 * min u i + 3 + (if u = i then 0 else 1) ≤ 3 * u + 3 * w + 8 := by
          rw [ite_eq_right hui]
          omega
        refine ⟨false, ?_⟩
        rw [← hfeq]
        exact hcmpU.le hbd
    obtain ⟨v3, hcmp3⟩ := hcmpAll
    have hdrU := xfer_run (M := prog) (self := .scDrainU f') (next := .scDrainV f')
      (k := .U) (ps := []) rfl List.nodupKeys_nil (by decide) () u v3 S2 hU2
    have hdrV := xfer_run (M := prog) (self := .scDrainV f') (next := .scan f')
      (k := .V) (ps := []) rfl List.nodupKeys_nil (by decide) () w false (update S2 .U [])
      (by simp [hV2'])
    set S3 := update (update S2 .U []) .V []
    have hpre : RunLe prog (8 * (u + w + 2)) ⟨some (.scan f), v₀, S⟩
        ⟨some (.scan f'), false, S3⟩ := by
      have ha : RunLe prog (1 + (u + 1) + (w + 1) + (3 * u + 3 * w + 8) + (u + 1) + (w + 1))
          ⟨some (.scan f), v₀, S⟩ ⟨some (.scan f'), false, S3⟩ :=
        ((((r0.trans hr1).trans hr2).le le_rfl).trans hcmp3).trans
          ((hdrU.trans hdrV).le le_rfl) |>.mono (by omega)
      exact ha.mono (by omega)
    obtain ⟨v', S', hrec, hEf, hE'f, hIf, hJf, hUf, hVf, hT1f, hT2f, hfrf⟩ :=
      ih f' false S3 (by simp [S3, hE2]) (by simp [S3, hI2]) (by simp [S3, hJ2])
        (by simp [S3]) (by simp [S3]) (by simp [S3, hT12]) (by simp [S3, hT22])
    have hlen_cons : (edgeBits ((u, w) :: es)).length = u + w + 2 + (edgeBits es).length := by
      rw [HamVerify.edgeBits_cons]; simp; omega
    have hbool : (f' || decide ((i, j) ∈ es)) = (f || decide ((i, j) ∈ (u, w) :: es)) := by
      dsimp only [f']
      by_cases h1 : (i, j) = (u, w) <;> by_cases h2 : (i, j) ∈ es <;> simp [h1, h2]
    rw [hbool] at hrec
    refine ⟨v', S', (hpre.trans hrec).mono (by omega), hEf, ?_, hIf, hJf, hUf, hVf, hT1f, hT2f,
      fun k hkE hkE' hkI hkJ hkU hkV hk1 hk2 => ?_⟩
    · rw [hE'f]
      have hS3E' : S3 .E' = (false :: List.replicate w true) ++
          ((false :: List.replicate u true) ++ S .E') := by
        simp [S3, hE'2, hE'1]
      rw [hS3E', HamVerify.edgeBits_cons]
      simp [List.reverse_append, List.reverse_replicate, List.append_assoc]
    · rw [hfrf k hkE hkE' hkI hkJ hkU hkV hk1 hk2]
      simp only [S3, update_of_ne hkV, update_of_ne hkU]
      exact (hfr2 k hkE hkE' hkV).trans (hfr1 k hkE hkE' hkU)

private theorem cellBody_run (es : List (ℕ × ℕ)) (i j : ℕ) (v₀ : Bool) (S : ∀ k, List (Γ k))
    (hE : S .E = edgeBits es) (hE' : S .E' = []) (hI : S .I = cnt () i) (hJ : S .J = cnt () j)
    (hU : S .U = []) (hV : S .V = []) (hT1 : S .T1 = []) (hT2 : S .T2 = []) :
    ∃ v' S', RunLe prog (9 * (edgeBits es).length + 3)
      ⟨some (.scan false), v₀, S⟩ ⟨some .innerHead, v', S'⟩ ∧
      S' .E = edgeBits es ∧ S' .E' = [] ∧
      S' .I = cnt () i ∧ S' .J = cnt () j ∧
      S' .U = [] ∧ S' .V = [] ∧ S' .T1 = [] ∧ S' .T2 = [] ∧
      S' (.un .O) = (if (i, j) ∈ es then oneCellBits else zeroCellBits) ++ S (.un .O) ∧
      ∀ k, k ≠ .E → k ≠ .E' → k ≠ .I → k ≠ .J → k ≠ .U → k ≠ .V → k ≠ .T1 → k ≠ .T2 →
        k ≠ .un .O → S' k = S k := by
  obtain ⟨v1, S1, hr1, hE1, hE'1, hI1, hJ1, hU1, hV1, hT11, hT21, hfr1⟩ :=
    scan_run i j es false v₀ S hE hI hJ hU hV hT1 hT2
  simp only [Bool.false_or] at hr1
  let f := decide ((i, j) ∈ es)
  have hE'1' : S1 .E' = (edgeBits es).reverse ++ [] := by rw [hE'1, hE']
  obtain ⟨v2, S2, hr2, hE'2, hE2, hfr2⟩ :=
    moveB_run (M := prog) (self := .restoreE f) (next := .emitCell f)
      (a := .E') (b := .E) (d := some) (g := id) rfl (by decide)
      (edgeBits es).reverse (edgeBits es).reverse [] v1 S1 hE'1'
      (by simp [IsBitBlock]) rfl
  have hr3 := emitR_run (M := prog) (self := .emitCell f) (next := .innerHead)
    (k := .un .O) (ys := if f then oneCellBits else zeroCellBits) rfl v2 S2
  set S3 := update S2 (.un .O) ((if f then oneCellBits else zeroCellBits) ++ S2 (.un .O))
  have hcell : (if f then oneCellBits else zeroCellBits) =
      if (i, j) ∈ es then oneCellBits else zeroCellBits := by
    dsimp only [f]; by_cases h : (i, j) ∈ es <;> simp [h]
  refine ⟨v2, S3, ((hr1.trans (hr2.le le_rfl)).trans (hr3.le le_rfl)).mono (by simp; omega),
    by rw [show S3 .E = S2 .E from update_of_ne (by decide) _ _, hE2, hE1]; simp,
    by rw [show S3 .E' = S2 .E' from update_of_ne (by decide) _ _, hE'2],
    by rw [show S3 .I = S2 .I from update_of_ne (by decide) _ _,
      hfr2 .I (by decide) (by decide), hI1],
    by rw [show S3 .J = S2 .J from update_of_ne (by decide) _ _,
      hfr2 .J (by decide) (by decide), hJ1],
    by rw [show S3 .U = S2 .U from update_of_ne (by decide) _ _,
      hfr2 .U (by decide) (by decide), hU1],
    by rw [show S3 .V = S2 .V from update_of_ne (by decide) _ _,
      hfr2 .V (by decide) (by decide), hV1],
    by rw [show S3 .T1 = S2 .T1 from update_of_ne (by decide) _ _,
      hfr2 .T1 (by decide) (by decide), hT11],
    by rw [show S3 .T2 = S2 .T2 from update_of_ne (by decide) _ _,
      hfr2 .T2 (by decide) (by decide), hT21],
    ?_, fun k hkE hkE' hkI hkJ hkU hkV hk1 hk2 hkO => ?_⟩
  · simp only [S3, update_self, hcell]
    rw [hfr2 (.un .O) (by decide) (by decide),
      hfr1 (.un .O) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)]
  · rw [show S3 k = S2 k from update_of_ne hkO _ _, hfr2 k hkE' hkE,
      hfr1 k hkE hkE' hkI hkJ hkU hkV hk1 hk2]

private theorem range_drop_sub_succ {n m : ℕ} (hm : m < n) :
    (List.range n).drop (n - (m + 1)) = (n - 1 - m) :: (List.range n).drop (n - m) := by
  have h1 : n - (m + 1) < (List.range n).length := by simp; omega
  rw [← List.cons_getElem_drop_succ (h := h1)]
  simp only [List.getElem_range]
  congr 1
  · omega
  · congr 1; omega

private theorem inner_run (es : List (ℕ × ℕ)) (n i : ℕ) (suf : List Bool) (v₀ : Bool)
    (S : ∀ k, List (Γ k))
    (hE : S .E = edgeBits es) (hE' : S .E' = []) (hI : S .I = cnt () i)
    (hJ : S .J = cnt () n) (hJ' : S .J' = [])
    (hU : S .U = []) (hV : S .V = []) (hT1 : S .T1 = []) (hT2 : S .T2 = [])
    (hO : S (.un .O) = suf) :
    ∃ S', RunLe prog (n * (9 * (edgeBits es).length + 4) + n + 2)
      ⟨some .innerHead, v₀, S⟩ ⟨some .outerHead, false, S'⟩ ∧
      S' .E = edgeBits es ∧ S' .E' = [] ∧ S' .I = cnt () i ∧
      S' .J = cnt () n ∧ S' .J' = [] ∧
      S' .U = [] ∧ S' .V = [] ∧ S' .T1 = [] ∧ S' .T2 = [] ∧
      S' (.un .O) = ((List.range n).flatMap fun j =>
        if (i, j) ∈ es then oneCellBits else zeroCellBits) ++ suf ∧
      ∀ k, k ≠ .E → k ≠ .E' → k ≠ .I → k ≠ .J → k ≠ .J' → k ≠ .U → k ≠ .V →
        k ≠ .T1 → k ≠ .T2 → k ≠ .un .O → S' k = S k := by
  let cell (j : ℕ) : List Bool := if (i, j) ∈ es then oneCellBits else zeroCellBits
  let P : ℕ → (∀ k, List (Γ k)) → Prop := fun m S₁ =>
    S₁ .E = edgeBits es ∧ S₁ .E' = [] ∧ S₁ .I = cnt () i ∧
    S₁ .U = [] ∧ S₁ .V = [] ∧ S₁ .T1 = [] ∧ S₁ .T2 = [] ∧
    S₁ (.un .O) = ((List.range n).drop (n - m)).flatMap cell ++ suf ∧
    ∀ k, k ≠ .E → k ≠ .E' → k ≠ .I → k ≠ .J → k ≠ .J' → k ≠ .U → k ≠ .V →
      k ≠ .T1 → k ≠ .T2 → k ≠ .un .O → S₁ k = S k
  have hP : ∀ m S₁ S₂, (∀ k, k ≠ .J → k ≠ .J' → S₂ k = S₁ k) → P m S₁ → P m S₂ := by
    intro m S₁ S₂ heq ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
    refine ⟨(heq .E (by decide) (by decide)).trans a1,
      (heq .E' (by decide) (by decide)).trans a2,
      (heq .I (by decide) (by decide)).trans a3,
      (heq .U (by decide) (by decide)).trans a4,
      (heq .V (by decide) (by decide)).trans a5,
      (heq .T1 (by decide) (by decide)).trans a6,
      (heq .T2 (by decide) (by decide)).trans a7,
      (heq (.un .O) (by decide) (by decide)).trans a8,
      fun k hkE hkE' hkI hkJ hkJ' hkU hkV hk1 hk2 hkO =>
        (heq k hkJ hkJ').trans (a9 k hkE hkE' hkI hkJ hkJ' hkU hkV hk1 hk2 hkO)⟩
  have h0 : P 0 S :=
    ⟨hE, hE', hI, hU, hV, hT1, hT2,
      by simp [List.drop_eq_nil_of_le (show (List.range n).length ≤ n by simp), hO],
      fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
  obtain ⟨S', hrun, hJ', hJ'', hPn⟩ :=
    forLoop_le (M := prog) (c := .J) (cd := .J') (uc := ()) (ucd := ())
      (head := .innerHead) (body := .scan false) (rest := .innerRest) (next := .outerHead)
      rfl rfl (by decide) n (9 * (edgeBits es).length + 3) P hP
      (fun m hm S₁ h1J h1J' ⟨aE, aE', aI, aU, aV, aT1, aT2, aO, afr⟩ => by
        obtain ⟨v', S₂, hr, bE, bE', bI, bJ, bU, bV, bT1, bT2, bO, bfr⟩ :=
          cellBody_run es i (n - 1 - m) true S₁ aE aE' aI h1J aU aV aT1 aT2
        refine ⟨v', S₂, hr, bJ.trans h1J.symm,
          (bfr .J' (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)),
          bE, bE', bI, bU, bV, bT1, bT2, ?_,
          fun k hkE hkE' hkI hkJ hkJ' hkU hkV hk1 hk2 hkO =>
            (bfr k hkE hkE' hkI hkJ hkU hkV hk1 hk2 hkO).trans
              (afr k hkE hkE' hkI hkJ hkJ' hkU hkV hk1 hk2 hkO)⟩
        rw [bO, aO, range_drop_sub_succ hm, List.flatMap_cons, List.append_assoc])
      v₀ S hJ hJ' h0
  obtain ⟨aE, aE', aI, aU, aV, aT1, aT2, aO, afr⟩ := hPn
  simp only [Nat.sub_self, List.drop_zero] at aO
  exact ⟨S', hrun, aE, aE', aI, hJ', hJ'', aU, aV, aT1, aT2, aO, afr⟩

private theorem outer_run (es : List (ℕ × ℕ)) (n : ℕ) (suf : List Bool) (v₀ : Bool)
    (S : ∀ k, List (Γ k))
    (hE : S .E = edgeBits es) (hE' : S .E' = [])
    (hI : S .I = cnt () n) (hI' : S .I' = [])
    (hJ : S .J = cnt () n) (hJ' : S .J' = [])
    (hU : S .U = []) (hV : S .V = []) (hT1 : S .T1 = []) (hT2 : S .T2 = [])
    (hO : S (.un .O) = suf) :
    ∃ S', RunLe prog (n * (n * (9 * (edgeBits es).length + 4) + n + 4) + n + 2)
      ⟨some .outerHead, v₀, S⟩ ⟨some .mvN, false, S'⟩ ∧
      S' .I = cnt () n ∧
      S' (.un .O) = ((List.range n).flatMap fun i =>
        ((List.range n).flatMap fun j =>
          if (i, j) ∈ es then oneCellBits else zeroCellBits) ++ [true, false]) ++ suf ∧
      ∀ k, k ≠ .E → k ≠ .E' → k ≠ .I → k ≠ .I' → k ≠ .J → k ≠ .J' → k ≠ .U → k ≠ .V →
        k ≠ .T1 → k ≠ .T2 → k ≠ .un .O → S' k = S k := by
  let row (i : ℕ) : List Bool :=
    ((List.range n).flatMap fun j =>
      if (i, j) ∈ es then oneCellBits else zeroCellBits) ++ [true, false]
  let P : ℕ → (∀ k, List (Γ k)) → Prop := fun m S₁ =>
    S₁ .E = edgeBits es ∧ S₁ .E' = [] ∧
    S₁ .J = cnt () n ∧ S₁ .J' = [] ∧
    S₁ .U = [] ∧ S₁ .V = [] ∧ S₁ .T1 = [] ∧ S₁ .T2 = [] ∧
    S₁ (.un .O) = ((List.range n).drop (n - m)).flatMap row ++ suf ∧
    ∀ k, k ≠ .E → k ≠ .E' → k ≠ .I → k ≠ .I' → k ≠ .J → k ≠ .J' → k ≠ .U → k ≠ .V →
      k ≠ .T1 → k ≠ .T2 → k ≠ .un .O → S₁ k = S k
  have hP : ∀ m S₁ S₂, (∀ k, k ≠ .I → k ≠ .I' → S₂ k = S₁ k) → P m S₁ → P m S₂ := by
    intro m S₁ S₂ heq ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
    refine ⟨(heq .E (by decide) (by decide)).trans a1,
      (heq .E' (by decide) (by decide)).trans a2,
      (heq .J (by decide) (by decide)).trans a3,
      (heq .J' (by decide) (by decide)).trans a4,
      (heq .U (by decide) (by decide)).trans a5,
      (heq .V (by decide) (by decide)).trans a6,
      (heq .T1 (by decide) (by decide)).trans a7,
      (heq .T2 (by decide) (by decide)).trans a8,
      (heq (.un .O) (by decide) (by decide)).trans a9,
      fun k hkE hkE' hkI hkI' hkJ hkJ' hkU hkV hk1 hk2 hkO =>
        (heq k hkI hkI').trans (a10 k hkE hkE' hkI hkI' hkJ hkJ' hkU hkV hk1 hk2 hkO)⟩
  have h0 : P 0 S :=
    ⟨hE, hE', hJ, hJ', hU, hV, hT1, hT2,
      by simp [List.drop_eq_nil_of_le (show (List.range n).length ≤ n by simp), hO],
      fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
  let B := n * (9 * (edgeBits es).length + 4) + n + 3
  obtain ⟨S', hrun, hI', _, hPn⟩ :=
    forLoop_le (M := prog) (c := .I) (cd := .I') (uc := ()) (ucd := ())
      (head := .outerHead) (body := .outerBody) (rest := .outerRest) (next := .mvN)
      rfl rfl (by decide) n B P hP
      (fun m hm S₁ h1I h1I' ⟨aE, aE', aJ, aJ', aU, aV, aT1, aT2, aO, afr⟩ => by
        have r1 := emitR_run (M := prog) (self := .outerBody) (next := .innerHead)
          (k := .un .O) (ys := [true, false]) rfl true S₁
        set S₂ := update S₁ (.un .O) ([true, false] ++ S₁ (.un .O))
        obtain ⟨S₃, hr2, bE, bE', bI, bJ, bJ', bU, bV, bT1, bT2, bO, bfr⟩ :=
          inner_run es n (n - 1 - m) ([true, false] ++ S₁ (.un .O)) true S₂
            (by simp [S₂, aE]) (by simp [S₂, aE']) (by simp [S₂, h1I])
            (by simp [S₂, aJ]) (by simp [S₂, aJ'])
            (by simp [S₂, aU]) (by simp [S₂, aV]) (by simp [S₂, aT1]) (by simp [S₂, aT2])
            (by simp [S₂])
        refine ⟨false, S₃, ((r1.le le_rfl).trans hr2).mono (by dsimp [B]; omega),
          bI.trans h1I.symm,
          (bfr .I' (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)).trans (by simp [S₂]),
          bE, bE', bJ, bJ', bU, bV, bT1, bT2, ?_,
          fun k hkE hkE' hkI hkI' hkJ hkJ' hkU hkV hk1 hk2 hkO =>
            (bfr k hkE hkE' hkI hkJ hkJ' hkU hkV hk1 hk2 hkO).trans
              ((update_of_ne hkO _ _).trans
                (afr k hkE hkE' hkI hkI' hkJ hkJ' hkU hkV hk1 hk2 hkO))⟩
        rw [bO, aO, range_drop_sub_succ hm, List.flatMap_cons]
        simp [row, List.append_assoc])
      v₀ S hI hI' h0
  obtain ⟨_, _, _, _, _, _, _, _, aO, afr⟩ := hPn
  simp only [Nat.sub_self, List.drop_zero] at aO
  have hB1 : B + 1 = n * (9 * (edgeBits es).length + 4) + n + 4 := rfl
  rw [hB1] at hrun
  exact ⟨S', hrun, hI', aO, afr⟩

/-! ### Phase 4: framing `n` and assembly -/

private theorem phase4_run (n : ℕ) (out : List Bool) (v₀ : Bool) (S : ∀ k, List (Γ k))
    (hI : S .I = cnt () n) (hA : S (.un .A) = []) (hH : S (.un .H) = [])
    (hT : S (.un .T) = []) (hO : S (.un .O) = out) :
    ∃ v' S', RunLe prog (709 * n + 305) ⟨some .mvN, v₀, S⟩ ⟨some .done, v', S'⟩ ∧
      S' (.un .O) = delimit (Computability.encodeNat n) ++ out := by
  have r1 := xfer_run (M := prog) (self := .mvN) (next := .bin (.emit .hv))
    (k := .I) (ps := [⟨.un .A, EmitSS.U⟩]) rfl (by simp [List.nodupKeys_cons]) (by decide) ()
    n v₀ S hI
  set S1 := addU [⟨.un .A, EmitSS.U⟩] n (update S .I [])
  have hS1A : S1 (.un .A) = cnt EmitSS.U n := by simp [S1, addU, hA]
  have hS1H : S1 (.un .H) = [] := by simp [S1, addU, hH]
  have hS1T : S1 (.un .T) = [] := by simp [S1, addU, hT]
  have hS1O : S1 (.un .O) = out := by simp [S1, addU, hO]
  obtain ⟨U, hrU, hUO, _, _, _, _⟩ :=
    UnaryNat.run_framed n out false (fun k => S1 (.un k)) hS1A hS1H hS1T hS1O
  have hAg : Agree unEmb (fun k => S1 (.un k)) S1 := fun k => by
    change S1 (.un k) = (S1 (.un k)).map id
    simp
  obtain ⟨S2, hr2, hAg2, _⟩ := runLe_embed binLabel embeds_bin hrU hAg
  refine ⟨false, S2, ((r1.le le_rfl).trans hr2).mono (by omega), ?_⟩
  have hO2 : S2 (.un .O) = (U .O).map id := hAg2 .O
  rw [hO2, List.map_id, hUO]

private theorem bad_run (v₀ : Bool) (S : ∀ k, List (Γ k)) (hO : S (.un .O) = []) :
    ∃ v' S', Run prog 1 ⟨some .bad, v₀, S⟩ ⟨some .done, v', S'⟩ ∧
      S' (.un .O) = bitEncode noBME := by
  refine ⟨v₀, update S (.un .O) ([false, false, false, true] ++ S (.un .O)),
    emitR_run (M := prog) (self := .bad) (next := .done) (k := .un .O)
      (ys := [false, false, false, true]) rfl v₀ S, ?_⟩
  simp [hO, bitEncode_noBME]

private noncomputable def timePoly : Polynomial ℕ :=
  Polynomial.C 100000 * (Polynomial.X + Polynomial.C 3) ^ 3

private theorem run_all (x : List Bool) :
    ∃ v' S', RunLe prog (timePoly.eval x.length)
      ⟨some .rdP0, false, update (fun _ => []) .X x⟩ ⟨some .done, v', S'⟩ ∧
      S' (.un .O) = reduceBME x := by
  set S0 : ∀ k, List (Γ k) := update (fun _ => []) .X x
  have hpoly : timePoly.eval x.length = 100000 * (x.length + 3) ^ 3 := by
    simp [timePoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X]
  have hcube : (x.length + 3) ^ 3 = (x.length + 3) * (x.length + 3) * (x.length + 3) := by ring
  rw [hpoly]
  have hrP0 := readU_run (c := .P0) (u := ()) (self := .rdP0) (next := .edLoop)
    (by decide) rfl x false S0 (by simp [S0])
  unfold reduceBME decodeE
  cases h1 : readUnaryLength x with
  | none =>
    rw [h1] at hrP0
    obtain ⟨v1, S1, hr1, hfr1⟩ := hrP0
    have hO1 : S1 (.un .O) = [] := by
      rw [hfr1 (.un .O) (by decide) (by decide)]; simp [S0]
    obtain ⟨v2, S2, hr2, hO2⟩ := bad_run v1 S1 hO1
    exact ⟨v2, S2, (hr1.trans hr2).le (by rw [hcube]; nlinarith), hO2⟩
  | some p1 =>
    obtain ⟨p₀, r⟩ := p1
    rw [h1] at hrP0
    obtain ⟨v1, S1, hr1, hX1, hP01, hfr1⟩ := hrP0
    have hlenx : p₀ + 1 + r.length = x.length := by
      have := (readUnaryLength_eq_some_iff x p₀ r).1 h1
      rw [this]; simp; omega
    have hP01' : S1 .P0 = cnt () p₀ := by
      rw [hP01]; simp [S0]
    have hed := edLoop_run p₀ r [] v1 S1 hX1 hP01'
      (by rw [hfr1 .E (by decide) (by decide)]; simp [S0, edgeBits])
      (by rw [hfr1 .U (by decide) (by decide)]; simp [S0])
      (by rw [hfr1 .V (by decide) (by decide)]; simp [S0])
      (by rw [hfr1 .T1 (by decide) (by decide)]; simp [S0])
      (by rw [hfr1 .T2 (by decide) (by decide)]; simp [S0])
    cases h2 : decodeEs r with
    | none =>
      rw [h2] at hed
      obtain ⟨v2, S2, hr2, hfr2⟩ := hed
      have hO2 : S2 (.un .O) = [] := by
        rw [hfr2 (.un .O) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide), hfr1 (.un .O) (by decide) (by decide)]
        simp [S0]
      obtain ⟨v3, S3, hr3, hO3⟩ := bad_run v2 S2 hO2
      exact ⟨v3, S3, (((hr1.le le_rfl).trans hr2).trans (hr3.le le_rfl)).mono
        (by rw [hcube]; nlinarith), by simp [h2, hO3]⟩
    | some es =>
      rw [h2] at hed
      by_cases hall : es.all (fun e => decide (e.1 < p₀ ∧ e.2 < p₀)) = true
      · simp only [hall, ite_true] at hed
        obtain ⟨v2, S2, hr2, _, hP02, hE2, hU2, hV2, hT12, hT22, hfr2⟩ := hed
        have hzero2 : ∀ k, k ≠ .X → k ≠ .E → k ≠ .P0 → k ≠ .U → k ≠ .V →
            k ≠ .T1 → k ≠ .T2 → S2 k = [] := fun k h1 h2 h3 h4 h5 h6 h7 => by
          rw [hfr2 k h1 h2 h3 h4 h5 h6 h7, hfr1 k h1 h3]; simp [S0, update_of_ne h1]
        obtain ⟨S3, hr3, hE3, hP03, hT13, hfr3⟩ := addTri_run p₀ es v2 S2 hP02 hE2 hT12
        obtain ⟨S4, hr4, hI4, hJ4, _, _, hO4, hfr4⟩ :=
          phase2_run p₀ false S3 hP03
            ((hfr3 .I (by decide) (by decide) (by decide)).trans
              (hzero2 .I (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide)))
            ((hfr3 .J (by decide) (by decide) (by decide)).trans
              (hzero2 .J (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide)))
            ((hfr3 .D (by decide) (by decide) (by decide)).trans
              (hzero2 .D (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide)))
            ((hfr3 (.un .O) (by decide) (by decide) (by decide)).trans
              (hzero2 (.un .O) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide)))
        let suf := [false, true, true, false] ++ List.replicate (distBound p₀) false ++ [true]
        obtain ⟨S5, hr5, hI5, hO5, hfr5⟩ :=
          outer_run (machineEdges p₀ es) (numSpecies p₀) suf false S4
            ((hfr4 .E (by decide) (by decide) (by decide) (by decide) (by decide)).trans hE3)
            ((hfr4 .E' (by decide) (by decide) (by decide) (by decide) (by decide)).trans
              ((hfr3 .E' (by decide) (by decide) (by decide)).trans
                (hzero2 .E' (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide))))
            hI4
            ((hfr4 .I' (by decide) (by decide) (by decide) (by decide) (by decide)).trans
              ((hfr3 .I' (by decide) (by decide) (by decide)).trans
                (hzero2 .I' (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide))))
            hJ4
            ((hfr4 .J' (by decide) (by decide) (by decide) (by decide) (by decide)).trans
              ((hfr3 .J' (by decide) (by decide) (by decide)).trans
                (hzero2 .J' (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide))))
            ((hfr4 .U (by decide) (by decide) (by decide) (by decide) (by decide)).trans
              ((hfr3 .U (by decide) (by decide) (by decide)).trans hU2))
            ((hfr4 .V (by decide) (by decide) (by decide) (by decide) (by decide)).trans
              ((hfr3 .V (by decide) (by decide) (by decide)).trans hV2))
            ((hfr4 .T1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hT13)
            ((hfr4 .T2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
              ((hfr3 .T2 (by decide) (by decide) (by decide)).trans hT22))
            hO4
        have hkeep : ∀ k : EmitSS.K, k ≠ .O → S5 (.un k) = [] := fun k hk => by
          have hneO : K.un k ≠ K.un .O := fun h => hk (K.un.inj h)
          rw [hfr5 (.un k) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
              (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
              (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
              (by intro h; cases h) hneO,
            hfr4 (.un k) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
              (by intro h; cases h) hneO,
            hfr3 (.un k) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h),
            hzero2 (.un k) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
              (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
              (by intro h; cases h)]
        obtain ⟨v6, S6, hr6, hO6⟩ :=
          phase4_run (numSpecies p₀) _ false S5 hI5
            (hkeep .A (by decide)) (hkeep .H (by decide)) (hkeep .T (by decide)) hO5
        have hEB_len : (edgeBits (machineEdges p₀ es)).length ≤ 12 * x.length + 24 := by
          have heq : edgeBits es = r := edgeBits_of_decodeEs h2
          have h1 := length_edgeBits_machineEdges p₀ es
          rw [heq] at h1
          omega
        have hN_le : numSpecies p₀ ≤ 16 * (x.length + 3) := by
          dsimp only [numSpecies]; omega
        have htot_bound :
            (p₀ + 1) + (18 * r.length + 1) + (12 * p₀ + 24) + (9 * (p₀ + 3) + 5) +
              (numSpecies p₀ *
                (numSpecies p₀ * (9 * (edgeBits (machineEdges p₀ es)).length + 4) +
                  numSpecies p₀ + 4) + numSpecies p₀ + 2) +
              (709 * numSpecies p₀ + 305) ≤ 100000 * (x.length + 3) ^ 3 := by
          set M := x.length + 3
          have hM3 : 3 ≤ M := by omega
          have hM2 : 9 ≤ M * M := by nlinarith
          have hM3' : 9 * M ≤ M * M * M := by nlinarith
          have hN : numSpecies p₀ ≤ 16 * M := hN_le
          have hE : (edgeBits (machineEdges p₀ es)).length ≤ 12 * M := by omega
          have hinner : 9 * (edgeBits (machineEdges p₀ es)).length + 4 ≤ 110 * M := by omega
          have hmid : numSpecies p₀ * (9 * (edgeBits (machineEdges p₀ es)).length + 4) +
              numSpecies p₀ + 4 ≤ 1800 * (M * M) := by
            have hmul := Nat.mul_le_mul hN hinner
            nlinarith
          have hout : numSpecies p₀ *
              (numSpecies p₀ * (9 * (edgeBits (machineEdges p₀ es)).length + 4) +
                numSpecies p₀ + 4) ≤ 28800 * (M * M * M) := by
            have hmul := Nat.mul_le_mul hN hmid
            nlinarith
          rw [show (x.length + 3) ^ 3 = M * M * M by dsimp [M]; ring]
          omega
        refine ⟨v6, S6,
          ((((((hr1.le le_rfl).trans hr2).trans (hr3.le le_rfl)).trans (hr4.le le_rfl)).trans
            hr5).trans hr6).mono htot_bound, ?_⟩
        simp only [h2, Option.map_some, hall, ite_true]
        rw [hO6, bitEncode_bmeOfGraph]
        simp only [suf, List.append_assoc]
        congr 1
        congr 1
        congr 1
        funext i
        congr 1
        congr 1
        funext j
        simp only [mem_machineEdges_iff]
      · simp only [Bool.not_eq_true] at hall
        simp only [hall, Bool.false_eq_true, ite_false] at hed
        obtain ⟨v2, S2, hr2, hfr2⟩ := hed
        have hO2 : S2 (.un .O) = [] := by
          rw [hfr2 (.un .O) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide), hfr1 (.un .O) (by decide) (by decide)]
          simp [S0]
        obtain ⟨v3, S3, hr3, hO3⟩ := bad_run v2 S2 hO2
        exact ⟨v3, S3, (((hr1.le le_rfl).trans hr2).trans (hr3.le le_rfl)).mono
          (by rw [hcube]; nlinarith),
          by simp only [h2, Option.map_some, hall, Bool.false_eq_true, ite_false, hO3]⟩

private abbrev comp : Cslib.Complexity.Host.Comp where
  K := K
  Γ := Γ
  L := Lab
  prog := prog
  ks := allK
  ks_nodup := allK_nodup
  mem_ks := mem_allK

end Machine

/-- **Polynomial-time computability of the 3-COLOR to BALANCED MINIMUM EVOLUTION reduction.**
The map `reduceBME` on bit strings is computable in polynomial time under the canonical bitstring
encoding. -/
public theorem isPolyTime_reduceBME : Cslib.Complexity.IsPolyTime reduceBME := by
  refine Cslib.Complexity.Host.isPolyTime_reduction (c := Machine.comp)
    (cX := .X) (cO := .un .O) (gX := id) (start := .rdP0) (done := .done)
    (Equiv.refl Bool) reduceBME Machine.timePoly rfl fun x => ?_
  obtain ⟨v, S', hrun, hO⟩ := Machine.run_all x
  refine ⟨v, S', ?_, ?_⟩
  · change RunLe Machine.prog (Machine.timePoly.eval x.length)
      ⟨some .rdP0, false, update (fun _ => []) .X (x.map id)⟩ ⟨some .done, v, S'⟩
    rw [List.map_id]
    exact hrun
  · change S' (.un .O) = (reduceBME x).map id
    rw [List.map_id]
    exact hO

end MetaMathlibExt.Complexity.NPComplete.BalancedMinimumEvolution
