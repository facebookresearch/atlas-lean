/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import all CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
public import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.BoolClosure

/-!
# A polynomial-time map from three-candidate weighted veto instances to MULTIPLE KNAPSACK

This module builds the bit-level half of the NP-membership proof for constructive coalitional
weighted manipulation under the three-candidate veto rule (Conitzer, Sandholm and Lang, J. ACM
54(3), 2007, Definition 1): a polynomial-time map `vetoMKMap` from encoded manipulation
instances to encoded MULTIPLE KNAPSACK instances. It does not use the manipulation problem.

On a bit string that decodes to a well-formed instance `(S, ws, p)` (every vote of `S` a ranking
of `0, 1, 2`, and `p < 3`), the map outputs an encoding of the instance with

* items `(w, 1)` for every manipulator weight `w`, then `(v + 1 + M, 1)` and
  `(v + 1 + 2M, 1)`,
* capacities `W + e₂ + M` and `W + e₁ + 2M`,
* target `n + 2`,

where `W = ws.sum`, `n = ws.length`, `M = W + e₁ + e₂ + 1`, `v` is the weight of the votes of `S`
ranking `p` last, and `e₁`, `e₂` are those of the lower and the higher of the two other
candidates (`vetoMKMap_of_valid`). The guarantee is about the decoded tuple: the map copies
manipulator weight payloads, so the output need not use canonical bytes. On every other input it
outputs the canonical encoding of the no-instance with no items, no knapsacks and target `1`
(`vetoMKMap_of_not_valid`).

The public results quantify over all bit strings `x : List Bool`: `vetoMKMap` is total,
`isPolyTime_vetoMKMap` says it is polynomial-time, and `vetoMKMap_of_valid` and
`vetoMKMap_of_not_valid` give its output on the two kinds of input. Validity is the test
`ManipulationInstance.instanceValid` on the decoded tuple, so noncanonical encodings of
well-formed instances count as valid.

The map is assembled, privately, from finite-state passes and the base polynomial-time sum: the
base PARTITION-to-SUBSET-SUM map computes the sum of a framed list of numbers, a router copies
the weights of the votes with a given last candidate, and a selector picks between
polynomial-time maps by a polynomial-time test. These helpers, and those it takes from
`ManipulationInstanceCheck` through `import all`, are not part of the interface.
-/

public section

namespace Cslib.Complexity.Karp.VetoManipulation

open MetaMathlibExt MetaMathlibExt.ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.Karp.ManipulationInstance
open MetaMathlibExt.Complexity.NPComplete.Partition

/-! ### Choosing between two maps -/

/-- One step of the selector: the first bit chooses whether to copy the payload of the
following frame or the raw rest after it. -/
private def selStep : Fin 7 → Bool → Fin 7 × List Bool
  | 0, b => (if b then 1 else 4, [])
  | 1, true => (2, [])
  | 1, false => (3, [])
  | 2, c => (1, [c])
  | 3, _ => (3, [])
  | 4, true => (5, [])
  | 4, false => (6, [])
  | 5, _ => (4, [])
  | 6, c => (6, [c])

/-- The selector pass. -/
private def selectBranch : List Bool → List Bool := scan selStep (fun _ => []) 0

private theorem select_drop (v : List Bool) : scan selStep (fun _ => []) 3 v = [] := by
  induction v with
  | nil => rfl
  | cons c v ih => exact ih

private theorem select_copy (v : List Bool) : scan selStep (fun _ => []) 6 v = v := by
  induction v with
  | nil => rfl
  | cons c v ih => simpa [scan, selStep] using ih

private theorem select_frame (u v : List Bool) :
    scan selStep (fun _ => []) 1 (delimit u ++ v) = u := by
  induction u with
  | nil => exact select_drop v
  | cons c u ih => simpa [scan, selStep, delimit] using ih

private theorem select_skip (u v : List Bool) :
    scan selStep (fun _ => []) 4 (delimit u ++ v) = v := by
  induction u with
  | nil => exact select_copy v
  | cons c u ih => simpa [scan, selStep, delimit] using ih

private theorem selectBranch_eq (b : Bool) (u v : List Bool) :
    selectBranch (b :: (delimit u ++ v)) = if b then u else v := by
  cases b
  · exact select_skip u v
  · exact select_frame u v

-- **Polynomial-time maps are closed under a polynomial-time case split.**
-- Public, without a page, for `CoalitionalManipulationBorda`.
theorem polyIte {b : List Bool → Bool} {f g : List Bool → List Bool} (hb : IsPolyTime b)
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime fun x => if b x then f x else g x := by
  have h₁ : IsPolyTime fun x => [b x] ++ (delimit (f x) ++ g x) :=
    polyAppend (IsPolyTime.comp hb isPolyTime_singleton) (polyAppend (hf.comp polyDelimit) hg)
  have h := IsPolyTime.comp h₁ (polyScan selStep (fun _ => []) 0)
  have he : (scan selStep (fun _ => []) 0 ∘ fun x => [b x] ++ (delimit (f x) ++ g x)) =
      fun x => if b x then f x else g x := by
    funext x
    exact selectBranch_eq (b x) (f x) (g x)
  rwa [he] at h

/-! ### Copying the weights of the votes with a given last candidate -/

/-- The class of the last entry seen. -/
private def lastAgg : Fin 4 → ℕ → Fin 4 := fun _ k => Fin.ofNat 4 k

/-- Checker state for the last entry of a ranking. -/
private abbrev RankLQ := Option (Fin 5 × Bool) × Fin 4

/-- One step of the last-entry checker. -/
private def rankLStep : RankLQ → Bool → RankLQ := frameFoldStep leafStep 0 leafRes lastAgg

/-- Router state inside one vote: in the ranking frame, or copying the weight (`true`) or
skipping it (`false`). -/
private abbrev RouteQ := (RankLQ × Bool) ⊕ Bool

/-- One step of the router inside a vote, for the candidate `c`. -/
private def routeStep (c : Fin 4) : RouteQ → Bool → RouteQ × List Bool
  | .inl (q, true), b => (.inl (rankLStep q b, false), [])
  | .inl (q, false), true => (.inl (q, true), [])
  | .inl (q, false), false => (.inr (frameFoldFin q == some c), [])
  | .inr true, b => (.inr true, [true, b])
  | .inr false, _ => (.inr false, [])

/-- Frame-wise transducer: runs `G` from `q₀` on every frame and emits `close` at its end. -/
private def tliftStep {Q : Type} (G : Q → Bool → Q × List Bool) (q₀ : Q) (close : Q → List Bool) :
    Option (Q × Bool) → Bool → Option (Q × Bool) × List Bool
  | none, true => (some (q₀, true), [])
  | none, false => (none, close q₀)
  | some (q, true), b => (some ((G q b).1, false), (G q b).2)
  | some (q, false), true => (some (q, true), [])
  | some (q, false), false => (none, close q)

/-- **The router for candidate `c`.** On a list of votes, emits one frame per vote: the vote's
weight payload if its ranking's last entry has class `c`, and an empty frame otherwise. -/
private def router (c : Fin 4) : List Bool → List Bool :=
  scan (tliftStep (routeStep c) (.inl ((none, 3), false)) fun _ => [false]) (fun _ => []) none

private theorem isPolyTime_router (c : Fin 4) : IsPolyTime (router c) := polyScan _ _ _

private theorem tlift_mid {Q : Type} (G : Q → Bool → Q × List Bool) (q₀ : Q)
    (close : Q → List Bool) (p r : List Bool) (q : Q) :
    scan (tliftStep G q₀ close) (fun _ => []) (some (q, false)) (delimit p ++ r) =
      scan G close q p ++ scan (tliftStep G q₀ close) (fun _ => []) none r := by
  induction p generalizing q with
  | nil => rfl
  | cons c p ih =>
    change (G q c).2 ++ scan (tliftStep G q₀ close) _ (some ((G q c).1, false))
      (delimit p ++ r) = _
    rw [ih]
    simp [scan]

private theorem tlift_frame {Q : Type} (G : Q → Bool → Q × List Bool) (q₀ : Q)
    (close : Q → List Bool) (p r : List Bool) :
    scan (tliftStep G q₀ close) (fun _ => []) none (delimit p ++ r) =
      scan G close q₀ p ++ scan (tliftStep G q₀ close) (fun _ => []) none r := by
  cases p with
  | nil => rfl
  | cons c p =>
    change (G q₀ c).2 ++ scan (tliftStep G q₀ close) _ (some ((G q₀ c).1, false))
      (delimit p ++ r) = _
    rw [tlift_mid]
    simp [scan]

private theorem tlift_flatten {Q : Type} (G : Q → Bool → Q × List Bool) (q₀ : Q)
    (close : Q → List Bool) (ps : List (List Bool)) :
    scan (tliftStep G q₀ close) (fun _ => []) none (ps.map delimit).flatten =
      (ps.map (scan G close q₀)).flatten := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [tlift_frame, ih]

private theorem delimit_eq' (l : List Bool) :
    delimit l = l.flatMap (fun c => [true, c]) ++ [false] := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [delimit, ih]

private theorem route_tail (c : Fin 4) (t : Bool) (w : List Bool) :
    scan (routeStep c) (fun _ => [false]) (.inr t) w = delimit (if t then w else []) := by
  induction w with
  | nil => cases t <;> rfl
  | cons b w ih =>
    cases t
    · simpa [scan, routeStep] using ih
    · simp only [scan, routeStep, ih, ite_true, delimit]
      rfl

private theorem route_vote (c : Fin 4) (rb wb : List Bool) (q : RankLQ) :
    scan (routeStep c) (fun _ => [false]) (.inl (q, false)) (delimit rb ++ wb) =
      delimit (if frameFoldFin (rb.foldl rankLStep q) == some c then wb else []) := by
  induction rb generalizing q with
  | nil => exact route_tail c _ wb
  | cons b rb ih => exact ih (rankLStep q b)

private theorem foldl_lastAgg (es : List (List Bool)) (a : Fin 4) :
    es.foldl (fun a e => lastAgg a (leafRes (e.foldl leafStep 0))) a =
      ((es.getLast?).map fun e => Fin.ofNat 4 (min (decodeNat e) 3)).getD a := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons, ih]
    cases es with
    | nil => simp [lastAgg, leafClass_eq]
    | cons e' es =>
      obtain ⟨z, hz⟩ : ∃ z, (e' :: es).getLast? = some z :=
        ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
      simp [hz]

/-- **What the router copies from one vote.** -/
private theorem router_vote (c : Fin 4) (rb wb : List Bool) :
    scan (routeStep c) (fun _ => [false]) (.inl ((none, 3), false)) (delimit rb ++ wb) =
      delimit (if (undelimitBlocks rb).map (fun es =>
          ((es.getLast?).map fun e => Fin.ofNat 4 (min (decodeNat e) 3)).getD 3) = some c
        then wb else []) := by
  rw [route_vote]
  unfold rankLStep
  rw [frameFoldFin_foldl]
  simp only [foldl_lastAgg, beq_iff_eq]

/-- **The router on one more vote.** -/
private theorem router_frame (c : Fin 4) (v r : List Bool) :
    router c (delimit v ++ r) =
      scan (routeStep c) (fun _ => [false]) (.inl ((none, 3), false)) v ++ router c r :=
  tlift_frame _ _ _ v r

/-! ### Sums of framed lists of numbers -/

/-- **The sum of a framed list of numbers**, through the base PARTITION-to-SUBSET-SUM map. -/
private def sumBits (y : List Bool) : List Bool := field true false (reduceToSubsetSum y)

private theorem isPolyTime_sumBits : IsPolyTime sumBits :=
  MembershipMachine.isPolyTime_reduceToSubsetSum.comp (polyField true false)

private theorem sumBits_flatten (ps : List (List Bool)) :
    sumBits (ps.map delimit).flatten = encodeNat (ps.map decodeNat).sum := by
  have h : bitDecode (α := List ℕ) (ps.map delimit).flatten = some (ps.map decodeNat) := by
    rw [decode_list_nat, undelimitBlocks_flatten_delimit]
    rfl
  rw [sumBits, reduceToSubsetSum, h]
  simp [Cslib.Complexity.Karp.encodeSS, field_delimit]

/-! ### Assembling the MULTIPLE KNAPSACK instance -/

/-- The framed list holding the single number `1`. -/
private def oneBits : List Bool := delimit [true]

/-- The votes field of an encoded instance. -/
private def votesBits (x : List Bool) : List Bool := field true false x

/-- The manipulator-weights field of an encoded instance. -/
private def weightsBits (x : List Bool) : List Bool := field true false (field false true x)

/-- Framed list whose sum is `M = W + e₁ + e₂ + 1`, for the two other candidates `lo`, `hi`. -/
private def bigBits (lo hi : Fin 4) (x : List Bool) : List Bool :=
  weightsBits x ++ (router lo (votesBits x) ++ (router hi (votesBits x) ++ oneBits))

/-- An item frame of weight given by the number bits `u` and value `1`. -/
private def itemBits (u : List Bool) : List Bool := delimit (delimit u ++ [true])

/-- The item list: `(w, 1)` for every manipulator weight `w`, then the two fillers. -/
private def itemsBits (c lo hi : Fin 4) (x : List Bool) : List Bool :=
  blocks [] (fun b => [true, true, true, b]) (fun _ => [true, false, true, true, false])
      (weightsBits x) ++
    (itemBits (sumBits (router c (votesBits x) ++ (oneBits ++ bigBits lo hi x))) ++
      itemBits (sumBits (router c (votesBits x) ++ (oneBits ++ (bigBits lo hi x ++
        bigBits lo hi x)))))

/-- The capacity list `[W + e₂ + M, W + e₁ + 2M]`. -/
private def capsBits (lo hi : Fin 4) (x : List Bool) : List Bool :=
  delimit (sumBits (weightsBits x ++ (router hi (votesBits x) ++ bigBits lo hi x))) ++
    delimit (sumBits (weightsBits x ++ (router lo (votesBits x) ++
      (bigBits lo hi x ++ bigBits lo hi x))))

/-- The target `n + 2`. -/
private def targetBits (x : List Bool) : List Bool :=
  sumBits (marks oneBits (weightsBits x) ++ (oneBits ++ oneBits))

/-- **The MULTIPLE KNAPSACK instance for preferred candidate `c`** and other candidates `lo`,
`hi`. -/
private def mkBits (c lo hi : Fin 4) (x : List Bool) : List Bool :=
  delimit (itemsBits c lo hi x) ++ (delimit (capsBits lo hi x) ++ targetBits x)

/-- The fixed no-instance: no items, no knapsacks, target `1`. -/
private def noMKBits : List Bool := bitEncode (([], [], 1) : List (ℕ × ℕ) × List ℕ × ℕ)

/-- **The veto-to-MULTIPLE-KNAPSACK map on bit strings.** A total function on all bit strings.
When `instanceValid x` holds it outputs an encoding of the MULTIPLE KNAPSACK instance built from
the decoded tuple (`vetoMKMap_of_valid`); on every other `x` it outputs the canonical bytes
`bitEncode ([], [], 1)` of a fixed no-instance (`vetoMKMap_of_not_valid`). -/
def vetoMKMap (x : List Bool) : List Bool :=
  if instanceValid x then
    (if decide (pClass x = 0) then mkBits 0 1 2 x
      else if decide (pClass x = 1) then mkBits 1 0 2 x else mkBits 2 0 1 x)
  else noMKBits

/-! ### The map is polynomial-time -/

private theorem polyConst (c : List Bool) : IsPolyTime fun _ : List Bool => c := by
  have h : scan (fun (_ : Unit) (_ : Bool) => ((), ([] : List Bool))) (fun _ => c) () =
      fun _ => c := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => simpa [scan] using ih
  exact h ▸ polyScan _ _ _

private theorem poly_votes : IsPolyTime votesBits := polyField true false

private theorem poly_weights : IsPolyTime weightsBits :=
  (polyField false true).comp (polyField true false)

private theorem poly_router (c : Fin 4) : IsPolyTime fun x => router c (votesBits x) :=
  poly_votes.comp (isPolyTime_router c)

private theorem poly_big (lo hi : Fin 4) : IsPolyTime (bigBits lo hi) :=
  polyAppend poly_weights (polyAppend (poly_router lo) (polyAppend (poly_router hi)
    (polyConst oneBits)))

private theorem poly_item {u : List Bool → List Bool} (hu : IsPolyTime u) :
    IsPolyTime fun x => itemBits (u x) :=
  (polyAppend (hu.comp polyDelimit) (polyConst [true])).comp polyDelimit

private theorem poly_items (c lo hi : Fin 4) : IsPolyTime (itemsBits c lo hi) :=
  polyAppend (poly_weights.comp (polyBlocks _ _ _))
    (polyAppend
      (poly_item ((polyAppend (poly_router c) (polyAppend (polyConst oneBits)
        (poly_big lo hi))).comp isPolyTime_sumBits))
      (poly_item ((polyAppend (poly_router c) (polyAppend (polyConst oneBits)
        (polyAppend (poly_big lo hi) (poly_big lo hi)))).comp isPolyTime_sumBits)))

private theorem poly_caps (lo hi : Fin 4) : IsPolyTime (capsBits lo hi) :=
  polyAppend
    (((polyAppend poly_weights (polyAppend (poly_router hi) (poly_big lo hi))).comp
      isPolyTime_sumBits).comp polyDelimit)
    (((polyAppend poly_weights (polyAppend (poly_router lo) (polyAppend (poly_big lo hi)
      (poly_big lo hi)))).comp isPolyTime_sumBits).comp polyDelimit)

private theorem poly_target : IsPolyTime targetBits :=
  (polyAppend (poly_weights.comp (polyBlocks _ _ _))
    (polyConst (oneBits ++ oneBits))).comp isPolyTime_sumBits

private theorem poly_mk (c lo hi : Fin 4) : IsPolyTime (mkBits c lo hi) :=
  polyAppend ((poly_items c lo hi).comp polyDelimit)
    (polyAppend ((poly_caps lo hi).comp polyDelimit) poly_target)

/-- **The veto-to-MULTIPLE-KNAPSACK map is polynomial-time.** `vetoMKMap`, a function on all bit
strings, valid or not, is polynomial-time (`IsPolyTime`). -/
theorem isPolyTime_vetoMKMap : IsPolyTime vetoMKMap :=
  polyIte isPolyTime_instanceValid
    (polyIte (isPolyTime_pClass_eq 0) (poly_mk 0 1 2)
      (polyIte (isPolyTime_pClass_eq 1) (poly_mk 1 0 2) (poly_mk 2 0 1)))
    (polyConst noMKBits)

/-! ### What the map outputs -/

-- Frames of the payloads `L`, concatenated.
-- Public, without a page, for `CoalitionalManipulationBorda`.
@[nolint docBlame]
abbrev frameList (L : List (List Bool)) : List Bool := (L.map delimit).flatten

private theorem frameList_append (A B : List (List Bool)) :
    frameList (A ++ B) = frameList A ++ frameList B := by
  simp [frameList]

-- Public, without a page, for `CoalitionalManipulationBorda`.
theorem decode_frameList {α : Type} [BitstringEncoding α] (L : List (List Bool)) :
    bitDecode (α := List α) (frameList L) = L.mapM (bitDecode (α := α)) := by
  rw [bitDecode_list_eq, undelimitBlocks_flatten_delimit]
  rfl

-- Public, without a page, for `CoalitionalManipulationBorda`.
theorem decode_prod_delimit {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a b : List Bool) :
    bitDecode (α := α × β) (delimit a ++ b) =
      (bitDecode (α := α) a).bind fun u => (bitDecode (α := β) b).map fun v => (u, v) := by
  rw [bitDecode_prod_eq, undelimit_delimit]
  rfl

-- The raw shape of an encoded instance.
-- Public, without a page, for `CoalitionalManipulationBorda`.
theorem raw_of_bitDecode {x : List Bool} {S : List (List ℕ × ℕ)} {T : List ℕ} {p : ℕ}
    (h : bitDecode (α := List (List ℕ × ℕ) × List ℕ × ℕ) x = some (S, T, p)) :
    ∃ vs ts pb, x = delimit (frameList vs) ++ (delimit (frameList ts) ++ pb) ∧
      vs.mapM (bitDecode (α := List ℕ × ℕ)) = some S ∧ T = ts.map decodeNat ∧
        p = decodeNat pb := by
  rw [bitDecode_prod_eq] at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨sb, r⟩, hx, S', hS', ⟨T', p'⟩, hr, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  rw [bitDecode_prod_eq] at hr
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hr
  obtain ⟨⟨tb, pb⟩, hr, T'', hT, p'', hp, he⟩ := hr
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rw [bitDecode_list_eq, Option.bind_eq_some_iff] at hS'
  obtain ⟨vs, hvs, hS'⟩ := hS'
  rw [decode_list_nat, Option.map_eq_some_iff] at hT
  obtain ⟨ts, hts, rfl⟩ := hT
  rw [bitDecode_nat_eq, Option.some.injEq] at hp
  refine ⟨vs, ts, pb, ?_, hS', rfl, hp.symm⟩
  dsimp only at hvs hts
  rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hx,
    (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hr, blocks_decode_sound hvs,
    blocks_decode_sound hts]

-- Public, without a page, for `CoalitionalManipulationBorda`.
theorem vote_raw {v : List Bool} {e : List ℕ × ℕ}
    (h : bitDecode (α := List ℕ × ℕ) v = some e) :
    ∃ es wb, v = delimit (frameList es) ++ wb ∧ e = (es.map decodeNat, decodeNat wb) := by
  rw [bitDecode_prod_eq] at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨rb, wb⟩, hv, l, hl, w, hw, rfl⟩ := h
  rw [decode_list_nat, Option.map_eq_some_iff] at hl
  obtain ⟨es, hes, rfl⟩ := hl
  rw [bitDecode_nat_eq, Option.some.injEq] at hw
  refine ⟨es, wb, ?_, by rw [hw]⟩
  dsimp only at hes
  rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hv, blocks_decode_sound hes]

private theorem lastClass_iff (es : List (List Bool)) {c : ℕ} (hc : c < 3) :
    (((es.getLast?).map fun e => Fin.ofNat 4 (min (decodeNat e) 3)).getD 3 = Fin.ofNat 4 c) ↔
      (es.map decodeNat).getLast? = some c := by
  rw [List.getLast?_map]
  rcases es.getLast? with _ | e
  · simp only [Option.map_none, Option.getD_none, reduceCtorEq, iff_false]
    rw [Fin.ext_iff]
    simp only [Fin.val_ofNat]
    omega
  · simp only [Option.map_some, Option.getD_some, Option.some.injEq, Fin.ext_iff,
      Fin.val_ofNat]
    omega

/-- The weights the router copies for candidate `c`, as decoded numbers. -/
private theorem router_decode {c : ℕ} (hc : c < 3) :
    ∀ (vs : List (List Bool)) (S : List (List ℕ × ℕ)),
      vs.mapM (bitDecode (α := List ℕ × ℕ)) = some S →
        ∃ L, router (Fin.ofNat 4 c) (frameList vs) = frameList L ∧
          L.map decodeNat = S.map fun e => if e.1.getLast? = some c then e.2 else 0
  | [], S, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, rfl⟩
  | v :: vs, S, h => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨e, he, S', hS', rfl⟩ := h
    obtain ⟨L, hL, hLv⟩ := router_decode hc vs S' hS'
    obtain ⟨es, wb, rfl, rfl⟩ := vote_raw he
    refine ⟨(if (es.map decodeNat).getLast? = some c then wb else []) :: L, ?_, ?_⟩
    · change router (Fin.ofNat 4 c) (delimit (delimit (frameList es) ++ wb) ++ frameList vs) =
        delimit _ ++ frameList L
      rw [router_frame, router_vote, undelimitBlocks_flatten_delimit, hL]
      simp only [Option.map_some, Option.some.injEq, lastClass_iff es hc]
    · simp only [List.map_cons, hLv]
      congr 1
      split <;> rfl

private theorem blocks_items (ts : List (List Bool)) :
    blocks [] (fun b => [true, true, true, b]) (fun _ => [true, false, true, true, false])
      (frameList ts) = frameList (ts.map fun t => delimit t ++ [true]) := by
  induction ts with
  | nil => exact blocks_nil _ _ _
  | cons t ts ih =>
    change blocks _ _ _ (delimit t ++ frameList ts) = delimit (delimit t ++ [true]) ++ frameList _
    rw [blocks_frame, ih]
    simp [delimit_eq', List.flatMap_append, List.flatMap_assoc]

private theorem mapM_items (P : List (List Bool)) :
    (P.map fun a => delimit a ++ [true]).mapM (bitDecode (α := ℕ × ℕ)) =
      some (P.map fun a => (decodeNat a, 1)) := by
  induction P with
  | nil => rfl
  | cons a P ih =>
    simp only [List.map_cons, List.mapM_cons, decode_prod_delimit, bitDecode_nat_eq, ih]
    rfl

private theorem decodeNat_one : decodeNat [true] = 1 := by decide

private theorem items_decode (ts : List (List Bool)) (u₁ u₂ : List Bool) :
    bitDecode (α := List (ℕ × ℕ)) (frameList (ts.map fun t => delimit t ++ [true]) ++
        (delimit (delimit u₁ ++ [true]) ++ delimit (delimit u₂ ++ [true]))) =
      some (ts.map (fun t => (decodeNat t, 1)) ++ [(decodeNat u₁, 1), (decodeNat u₂, 1)]) := by
  have h : frameList (ts.map fun t => delimit t ++ [true]) ++
      (delimit (delimit u₁ ++ [true]) ++ delimit (delimit u₂ ++ [true])) =
        frameList ((ts ++ [u₁, u₂]).map fun t => delimit t ++ [true]) := by
    simp [frameList]
  rw [h, decode_frameList, mapM_items, List.map_append]
  rfl

private theorem caps_decode (u₁ u₂ : List Bool) :
    bitDecode (α := List ℕ) (delimit u₁ ++ delimit u₂) = some [decodeNat u₁, decodeNat u₂] := by
  have h : delimit u₁ ++ delimit u₂ = frameList [u₁, u₂] := by simp [frameList]
  rw [h, decode_frameList, mapM_decode_nat]
  rfl

/-- The vote weight of candidate `c`: the total weight of the votes ranking `c` last. -/
private abbrev vetoW (S : List (List ℕ × ℕ)) (c : ℕ) : ℕ :=
  (S.map fun e => if e.1.getLast? = some c then e.2 else 0).sum

private theorem mkBits_decode {vs ts : List (List Bool)} {pb : List Bool}
    {S : List (List ℕ × ℕ)} (hS : vs.mapM (bitDecode (α := List ℕ × ℕ)) = some S)
    {c lo hi : ℕ} (hc : c < 3) (hlo : lo < 3) (hhi : hi < 3) :
    bitDecode (α := List (ℕ × ℕ) × List ℕ × ℕ)
        (mkBits (Fin.ofNat 4 c) (Fin.ofNat 4 lo) (Fin.ofNat 4 hi)
          (delimit (frameList vs) ++ (delimit (frameList ts) ++ pb))) =
      some ((ts.map decodeNat).map (·, 1) ++
          [(vetoW S c + 1 + ((ts.map decodeNat).sum + vetoW S lo + vetoW S hi + 1), 1),
            (vetoW S c + 1 + 2 * ((ts.map decodeNat).sum + vetoW S lo + vetoW S hi + 1), 1)],
        [(ts.map decodeNat).sum + vetoW S hi +
            ((ts.map decodeNat).sum + vetoW S lo + vetoW S hi + 1),
          (ts.map decodeNat).sum + vetoW S lo +
            2 * ((ts.map decodeNat).sum + vetoW S lo + vetoW S hi + 1)],
        (ts.map decodeNat).length + 2) := by
  obtain ⟨Lc, hLc, hvc⟩ := router_decode hc vs S hS
  obtain ⟨Llo, hLlo, hvlo⟩ := router_decode hlo vs S hS
  obtain ⟨Lhi, hLhi, hvhi⟩ := router_decode hhi vs S hS
  have hv : votesBits (delimit (frameList vs) ++ (delimit (frameList ts) ++ pb)) =
      frameList vs := by
    simp [votesBits, field_delimit]
  have hw : weightsBits (delimit (frameList vs) ++ (delimit (frameList ts) ++ pb)) =
      frameList ts := by
    simp [weightsBits, field_delimit]
  have hone : oneBits = frameList [[true]] := rfl
  have hbig : bigBits (Fin.ofNat 4 lo) (Fin.ofNat 4 hi)
      (delimit (frameList vs) ++ (delimit (frameList ts) ++ pb)) =
        frameList (ts ++ (Llo ++ (Lhi ++ [[true]]))) := by
    simp only [bigBits, hv, hw, hLlo, hLhi, hone, frameList_append]
  unfold mkBits itemsBits capsBits targetBits
  simp only [hv, hw, hbig, hLc, hLlo, hLhi, hone, ← frameList_append, sumBits_flatten, itemBits,
    blocks_items, marks_frames]
  have hrep : (List.replicate ts.length (frameList [[true]])).flatten =
      frameList (List.replicate ts.length [true]) := by
    simp [frameList, List.map_replicate]
  rw [decode_prod_delimit, items_decode, decode_prod_delimit, caps_decode, hrep, ← frameList_append,
    sumBits_flatten, bitDecode_nat_eq]
  simp only [Option.bind_some, Option.map_some, decode_encodeNat, List.map_append,
    List.sum_append, hvc, hvlo, hvhi, List.map_map, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, decodeNat_one, List.map_replicate, List.sum_replicate, List.length_map]
  simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true, vetoW,
    Function.comp_def, List.append_cancel_left_eq, smul_eq_mul, mul_one]
  omega

/-- **The map on well-formed instances, up to decoding.** For every bit string `x` and all
`S`, `ws`, `p` with `bitDecode x = some (S, ws, p)`, every ranking of `S` a permutation of
`[0, 1, 2]` and `p < 3`, the output `vetoMKMap x` decodes to the MULTIPLE KNAPSACK instance with
items `(w, 1)` for `w ∈ ws` in order, then `(v + 1 + M, 1)` and `(v + 1 + 2M, 1)`; capacities
`W + e₂ + M` and `W + e₁ + 2M`; and target `n + 2`. Here `W` and `n` are the sum and length of
`ws`, `M = W + e₁ + e₂ + 1`, `V c` is the total weight of the votes of `S` whose ranking ends
in `c`, `v = V p`, and `e₁`, `e₂` are `V` of the lower and of the higher of the two other
candidates. The guarantee is about the decoded value: the output copies the manipulator weight
payloads of `x` bit for bit, so it need not be the canonical bytes of that instance. -/
theorem vetoMKMap_of_valid {x : List Bool} {S : List (List ℕ × ℕ)} {ws : List ℕ} {p : ℕ}
    (h : bitDecode (α := List (List ℕ × ℕ) × List ℕ × ℕ) x = some (S, ws, p))
    (hS : ∀ v ∈ S, v.1.Perm [0, 1, 2]) (hp : p < 3) :
    bitDecode (α := List (ℕ × ℕ) × List ℕ × ℕ) (vetoMKMap x) =
      let V := fun c => (S.map fun b => if b.1.getLast? = some c then b.2 else 0).sum
      let v := V p
      let e₁ := V (if p = 0 then 1 else 0)
      let e₂ := V (if p = 2 then 1 else 2)
      some (ws.map (·, 1) ++
          [(v + 1 + (ws.sum + e₁ + e₂ + 1), 1), (v + 1 + 2 * (ws.sum + e₁ + e₂ + 1), 1)],
        [ws.sum + e₂ + (ws.sum + e₁ + e₂ + 1), ws.sum + e₁ + 2 * (ws.sum + e₁ + e₂ + 1)],
        ws.length + 2) := by
  have hv : instanceValid x = true := (instanceValid_eq_true_iff x).mpr ⟨S, ws, p, h, hS, hp⟩
  have hpc : pClass x = p := by rw [pClass_of_bitDecode h]; omega
  obtain ⟨vs, ts, pb, rfl, hvs, rfl, -⟩ := raw_of_bitDecode h
  unfold vetoMKMap
  rw [hv, hpc]
  rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl <;> simp only [↓reduceIte]
  · exact mkBits_decode (c := 0) (lo := 1) (hi := 2) hvs (by decide) (by decide) (by decide)
  · exact mkBits_decode (c := 1) (lo := 0) (hi := 2) hvs (by decide) (by decide) (by decide)
  · exact mkBits_decode (c := 2) (lo := 0) (hi := 1) hvs (by decide) (by decide) (by decide)

/-- **The map on every other bit string, exactly.** For every bit string `x` that does not decode
to a well-formed instance (it fails to decode, or decodes to a tuple with a vote whose ranking
is not a permutation of `[0, 1, 2]`, or with `p ≥ 3`), `vetoMKMap x` is exactly the canonical
bytes `bitEncode ([], [], 1)`: no items, no knapsacks and target `1`. -/
theorem vetoMKMap_of_not_valid {x : List Bool}
    (h : ¬ ∃ S T p, bitDecode (α := List (List ℕ × ℕ) × List ℕ × ℕ) x = some (S, T, p) ∧
      (∀ v ∈ S, v.1.Perm [0, 1, 2]) ∧ p < 3) :
    vetoMKMap x = bitEncode (([], [], 1) : List (ℕ × ℕ) × List ℕ × ℕ) := by
  have hv : ¬ instanceValid x = true := by rwa [instanceValid_eq_true_iff]
  simp only [vetoMKMap, hv]
  rfl

end Cslib.Complexity.Karp.VetoManipulation
