/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction
public import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.EmitEdge
public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Frame
public import CSLibExt.Computability.Complexity.Host
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stage 2 polynomial-time machine: emitting the partial-grid DOMINATING SET encoding

Reads a Stage-1 padded string `1^n 0 1^m 0 flatBits` (`n ≥ 1`, `m ≥ 1`) and outputs the canonical
bitstring encoding `bitEncode (gridInstance m n flatBits)`. Any string not starting with
`1^n 0 1^m 0` (`n, m ≥ 1`) is mapped to `bitEncode trivialYesInstance`.

The right-to-left tuple serialization pattern (combining `UnaryNat`, `EmitEdge`, `emitFrame`, and
`moveB` inside `Host.isPolyTime_reduction`) is adapted from
`CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.EmitGrid

open Turing Function MetaMathlibExt MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DensestKSubgraph.Internal
open Cslib.Complexity.SatVerifier (Sym)
open Computability (encodeNat)
open MetaMathlibExt.Complexity.NPComplete.DominatingSet
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.Gadgets
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction

/-! ### Pure Stage-2 specification -/

/- Parse a unary prefix `1^k 0` from a bitstring. -/
def parseUnary : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: r => some (0, r)
  | true :: r => (parseUnary r).map fun p => (p.1 + 1, p.2)

/- Parse `1^n 0 1^m 0 bits` with `n ≥ 1` and `m ≥ 1`. -/
def parseHeader (x : List Bool) : Option (ℕ × ℕ × List Bool) :=
  match parseUnary x with
  | some (n, r₁) =>
    if n = 0 then none
    else match parseUnary r₁ with
      | some (m, bits) => if m = 0 then none else some (n, m, bits)
      | none => none
  | none => none

/- Stage-2 reduction map from padded grid strings to encoded DOMINATING SET instances. -/
def emitGrid (x : List Bool) : List Bool :=
  match parseHeader x with
  | some (n, m, bits) => bitEncode (gridInstance m n bits)
  | none => bitEncode trivialYesInstance

theorem parseUnary_replicate (k : ℕ) (r : List Bool) :
    parseUnary (List.replicate k true ++ false :: r) = some (k, r) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, parseUnary, ih]

theorem parseHeader_padded {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (bits : List Bool) :
    parseHeader (List.replicate n true ++ false :: (List.replicate m true ++ false :: bits)) =
      some (n, m, bits) := by
  simp [parseHeader, parseUnary_replicate, Nat.ne_of_gt hn, Nat.ne_of_gt hm]

theorem parseHeader_nil : parseHeader [] = none := rfl

private theorem parseUnary_length {x : List Bool} {k : ℕ} {r : List Bool}
    (h : parseUnary x = some (k, r)) : k + 1 + r.length = x.length := by
  induction x generalizing k with
  | nil => simp [parseUnary] at h
  | cons b x ih =>
    cases b with
    | false =>
      simp only [parseUnary, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp; omega
    | true =>
      simp only [parseUnary, Option.map_eq_some_iff] at h
      obtain ⟨⟨k', r'⟩, hk', heq⟩ := h
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      have := ih hk'
      simp; omega

/-! ### Stacks, sites, labels, and program -/

/- Stacks of the Stage-2 grid-emitting machine. -/
inductive K
  | X | nCnt | mCnt | cols | cur | other | kCnt | tmp | fbuf
  | edge (k : EmitEdge.K)
  | num (k : EmitSS.K)
  deriving DecidableEq

/- Fintype instance for `K`. -/
instance instFintypeK : Fintype K where
  elems := {K.X, .nCnt, .mCnt, .cols, .cur, .other, .kCnt, .tmp, .fbuf} ∪
    Finset.univ.image K.edge ∪ Finset.univ.image K.num
  complete k := by cases k <;> simp

/- Stack alphabets of the Stage-2 grid-emitting machine. -/
@[reducible] def Γ : K → Type
  | .X | .fbuf => Bool
  | .edge k => EmitEdge.Γ k
  | .num k => EmitSS.Γ k
  | _ => Sym

/- Fintype instance for `Γ`. -/
instance instFintypeΓ (k : K) : Fintype (Γ k) := by
  cases k with
  | edge ek =>
    cases ek with
    | «local» lk => cases lk <;> infer_instance
    | _ => infer_instance
  | num nk => cases nk <;> infer_instance
  | _ => infer_instance

/- All constant-offset edge emission sites in the variable and tile loops. -/
inductive Site
  | varList (idx : Fin varEdges.length)
  | varPos | varNeg
  | tileList (idx : Fin tileBaseEdges.length)
  | tileOr | tileRight | tileHoriz | tileVert
  deriving DecidableEq

/- Explicit equivalence witnessing finiteness of `Site`. -/
def siteEquiv : Site ≃ Fin varEdges.length ⊕ Fin tileBaseEdges.length ⊕ Fin 6 where
  toFun
    | .varList i => .inl i
    | .tileList i => .inr (.inl i)
    | .varPos => .inr (.inr 0)
    | .varNeg => .inr (.inr 1)
    | .tileOr => .inr (.inr 2)
    | .tileRight => .inr (.inr 3)
    | .tileHoriz => .inr (.inr 4)
    | .tileVert => .inr (.inr 5)
  invFun
    | .inl i => .varList i
    | .inr (.inl i) => .tileList i
    | .inr (.inr ⟨0, _⟩) => .varPos
    | .inr (.inr ⟨1, _⟩) => .varNeg
    | .inr (.inr ⟨2, _⟩) => .tileOr
    | .inr (.inr ⟨3, _⟩) => .tileRight
    | .inr (.inr ⟨4, _⟩) => .tileHoriz
    | .inr (.inr ⟨5, _⟩) => .tileVert
  left_inv s := by cases s <;> rfl
  right_inv x := by
    rcases x with i | i | k
    · rfl
    · rfl
    · fin_cases k <;> rfl

/- Fintype instance for `Site`. -/
instance instFintypeSite : Fintype Site := Fintype.ofEquiv _ siteEquiv.symm

/- Sub-phases for emitting one offset edge `(srcA + du, srcB + dv)`. -/
inductive EPh | copyA | restA | addA | copyB | restB | addB | run (l : EmitEdge.Lab)
  deriving DecidableEq

/- Fintype instance for `EPh`. -/
instance instFintypeEPh : Fintype EPh where
  elems := {EPh.copyA, .restA, .addA, .copyB, .restB, .addB} ∪ Finset.univ.image EPh.run
  complete p := by cases p <;> simp

/- Labels of the Stage-2 grid-emitting machine. -/
inductive Lab
  | parseN | parseM | badOut
  | initVar | restNInit | varHead | varStep
  | rowHead | loadCols | restNRow | tileHead
  | tileCheckOr | tileCheckRight | tileCheckVert | tileStep
  | emit (s : Site) (ph : EPh)
  | serK (l : UnaryNat.Lab)
  | frameE | unrevE
  | serN (l : UnaryNat.Lab)
  | done
  deriving DecidableEq

/- Explicit equivalence witnessing finiteness of `Lab`. -/
def labEquiv : Lab ≃ Fin 18 ⊕ (Site × EPh) ⊕ UnaryNat.Lab ⊕ UnaryNat.Lab where
  toFun
    | .parseN => .inl 0 | .parseM => .inl 1 | .badOut => .inl 2
    | .initVar => .inl 3 | .restNInit => .inl 4 | .varHead => .inl 5 | .varStep => .inl 6
    | .rowHead => .inl 7 | .loadCols => .inl 8 | .restNRow => .inl 9 | .tileHead => .inl 10
    | .tileCheckOr => .inl 11 | .tileCheckRight => .inl 12 | .tileCheckVert => .inl 13
    | .tileStep => .inl 14 | .frameE => .inl 15 | .unrevE => .inl 16 | .done => .inl 17
    | .emit s ph => .inr (.inl (s, ph))
    | .serK l => .inr (.inr (.inl l))
    | .serN l => .inr (.inr (.inr l))
  invFun
    | .inl ⟨0, _⟩ => .parseN | .inl ⟨1, _⟩ => .parseM | .inl ⟨2, _⟩ => .badOut
    | .inl ⟨3, _⟩ => .initVar | .inl ⟨4, _⟩ => .restNInit | .inl ⟨5, _⟩ => .varHead
    | .inl ⟨6, _⟩ => .varStep | .inl ⟨7, _⟩ => .rowHead | .inl ⟨8, _⟩ => .loadCols
    | .inl ⟨9, _⟩ => .restNRow | .inl ⟨10, _⟩ => .tileHead | .inl ⟨11, _⟩ => .tileCheckOr
    | .inl ⟨12, _⟩ => .tileCheckRight | .inl ⟨13, _⟩ => .tileCheckVert | .inl ⟨14, _⟩ => .tileStep
    | .inl ⟨15, _⟩ => .frameE | .inl ⟨16, _⟩ => .unrevE | .inl ⟨17, _⟩ => .done
    | .inl ⟨_ + 18, h⟩ => absurd h (by omega)
    | .inr (.inl (s, ph)) => .emit s ph
    | .inr (.inr (.inl l)) => .serK l
    | .inr (.inr (.inr l)) => .serN l
  left_inv l := by cases l <;> rfl
  right_inv x := by
    rcases x with k | ⟨s, ph⟩ | l | l
    · fin_cases k <;> rfl
    · rfl
    · rfl
    · rfl

/- Fintype instance for `Lab`. -/
instance instFintypeLab : Fintype Lab := Fintype.ofEquiv _ labEquiv.symm

/- Whether the second endpoint of `s` uses `other` (`true`) or `cur` (`false`). -/
def siteUseOther : Site → Bool
  | .varPos | .varNeg | .tileVert => true
  | _ => false

/- Constant endpoint offsets `(du, dv)` for each site. -/
def siteOffsets : Site → ℕ × ℕ
  | .varList i => varEdges[i.1]
  | .varPos => (vPosOut, tInV)
  | .varNeg => (vNegOut, tileV + tInV)
  | .tileList i => tileBaseEdges[i.1]
  | .tileOr => tileOrEdge
  | .tileRight => tileRightEdge
  | .tileHoriz => (tOutH, tileV + tInH)
  | .tileVert => (tOutV, tInV)

/- Continuation label after emitting edge site `s`. -/
def siteNext : Site → Lab
  | .varList i =>
    if h : i.1 + 1 < varEdges.length then .emit (.varList ⟨i.1 + 1, h⟩) .copyA
    else .emit .varPos .copyA
  | .varPos => .emit .varNeg .copyA
  | .varNeg => .varStep
  | .tileList i =>
    if h : i.1 + 1 < tileBaseEdges.length then .emit (.tileList ⟨i.1 + 1, h⟩) .copyA
    else .tileCheckOr
  | .tileOr => .tileCheckRight
  | .tileRight => .emit .tileHoriz .copyA
  | .tileHoriz => .tileCheckVert
  | .tileVert => .tileStep

/- Stack embedding of `EmitEdge`. -/
def edgeEmb : SEmb EmitEdge.Γ Γ where
  e := K.edge
  inj _ _ h := K.edge.inj h
  ι _ := Equiv.refl _

/- Label redirection for `EmitEdge` at site `s`. -/
def edgeRedirect (s : Site) : EmitEdge.Lab → Lab
  | .done => siteNext s
  | l => .emit s (.run l)

/- Stack routing for `UnaryNat` (`isN = false` reads `kCnt`, `isN = true` reads `cur`). -/
def numSlot (isN : Bool) : EmitSS.K → K
  | .A => if isN then .cur else .kCnt
  | k => .num k

/- Stack embedding of `UnaryNat`. -/
def numEmb (isN : Bool) : SEmb EmitSS.Γ Γ where
  e := numSlot isN
  inj a b h := by cases isN <;> cases a <;> cases b <;> cases h <;> rfl
  ι k := by cases isN <;> cases k <;> exact Equiv.refl _

/- Label redirection for `UnaryNat`. -/
def numRedirect (isN : Bool) : UnaryNat.Lab → Lab
  | .done => if isN then .done else .frameE
  | l => if isN then .serN l else .serK l

/- Unary counter tick symbol. -/
abbrev U : Sym := EmitSS.U

/- Program of the Stage-2 grid-emitting machine. -/
def prog : Lab → TM2.Stmt Γ Lab Bool
  | .parseN => .peek .X (fun _ o => o.isSome) <| .branch id
      (.pop .X (fun _ o => o.getD false) <| .branch id
        (.push .nCnt (fun _ => U) (.goto fun _ => .parseN))
        (.peek .nCnt (fun _ o => o.isSome) <| .branch id
          (.goto fun _ => .parseM) (.goto fun _ => .badOut)))
      (.goto fun _ => .badOut)
  | .parseM => .peek .X (fun _ o => o.isSome) <| .branch id
      (.pop .X (fun _ o => o.getD false) <| .branch id
        (.push .mCnt (fun _ => U) (.goto fun _ => .parseM))
        (.peek .mCnt (fun _ o => o.isSome) <| .branch id
          (.goto fun _ => .initVar) (.goto fun _ => .badOut)))
      (.goto fun _ => .badOut)
  | .badOut => emitR (.num .O) (bitEncode trivialYesInstance) .done
  | .initVar => .pop .nCnt (fun _ o => o.isSome) <| .branch id
      (pushList .other (cnt U varV) <|
        .push .cols (fun _ => U) <| .push .tmp (fun _ => U) (.goto fun _ => .initVar))
      (.goto fun _ => .restNInit)
  | .restNInit => xfer .tmp [⟨.nCnt, U⟩] .restNInit .varHead
  | .varHead => decr .cols .rowHead (.emit (.varList ⟨0, by decide⟩) .copyA)
  | .varStep =>
      pushList .cur (cnt U varV) <|
      pushList .other (cnt U (2 * tileV)) <|
      pushList .kCnt (cnt U varK) (.goto fun _ => .varHead)
  | .rowHead => decr .mCnt (.serK (.emit .hv)) .loadCols
  | .loadCols => .pop .nCnt (fun _ o => o.isSome) <| .branch id
      (.push .cols (fun _ => U) <| .push .cols (fun _ => U) <|
        .push .tmp (fun _ => U) (.goto fun _ => .loadCols))
      (.goto fun _ => .restNRow)
  | .restNRow => xfer .tmp [⟨.nCnt, U⟩] .restNRow .tileHead
  | .tileHead => decr .cols .rowHead (.emit (.tileList ⟨0, by decide⟩) .copyA)
  | .tileCheckOr => .pop .X (fun _ o => o.getD false) <| .branch id
      (.goto fun _ => .emit .tileOr .copyA) (.goto fun _ => .tileCheckRight)
  | .tileCheckRight => .peek .cols (fun _ o => o.isSome) <| .branch id
      (.goto fun _ => .emit .tileRight .copyA) (.goto fun _ => .tileCheckVert)
  | .tileCheckVert => .peek .mCnt (fun _ o => o.isSome) <| .branch id
      (.goto fun _ => .emit .tileVert .copyA) (.goto fun _ => .tileStep)
  | .tileStep =>
      pushList .cur (cnt U tileV) <|
      pushList .other (cnt U tileV) <|
      pushList .kCnt (cnt U tileK) (.goto fun _ => .tileHead)
  | .emit s .copyA => xfer .cur [⟨.edge (.local .A), U⟩, ⟨.tmp, U⟩]
      (.emit s .copyA) (.emit s .restA)
  | .emit s .restA => xfer .tmp [⟨.cur, U⟩] (.emit s .restA) (.emit s .addA)
  | .emit s .addA => emit (.edge (.local .A)) (cnt U (siteOffsets s).1) (.emit s .copyB)
  | .emit s .copyB =>
      if siteUseOther s then
        xfer .other [⟨.edge .second, U⟩, ⟨.tmp, U⟩] (.emit s .copyB) (.emit s .restB)
      else
        xfer .cur [⟨.edge .second, U⟩, ⟨.tmp, U⟩] (.emit s .copyB) (.emit s .restB)
  | .emit s .restB =>
      if siteUseOther s then
        xfer .tmp [⟨.other, U⟩] (.emit s .restB) (.emit s .addB)
      else
        xfer .tmp [⟨.cur, U⟩] (.emit s .restB) (.emit s .addB)
  | .emit s .addB => emit (.edge .second) (cnt U (siteOffsets s).2)
      (.emit s (.run (.code false (.emit .hv))))
  | .emit s (.run l) => mapS edgeEmb (edgeRedirect s) (EmitEdge.prog l)
  | .serK l => mapS (numEmb false) (numRedirect false) (UnaryNat.prog false l)
  | .frameE => emitFrame (.edge .output) .fbuf some id .frameE .unrevE
  | .unrevE => moveB .fbuf (.num .O) some id .unrevE (.serN (.emit .hv))
  | .serN l => mapS (numEmb true) (numRedirect true) (UnaryNat.prog true l)
  | .done => .halt

private theorem embeds_edge (s : Site) :
    Embeds edgeEmb (edgeRedirect s) EmitEdge.prog prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem embeds_num (isN : Bool) :
    Embeds (numEmb isN) (numRedirect isN) (UnaryNat.prog isN) prog := by
  intro l; cases isN <;> cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

/-! ### Stack layout and step-by-step verification -/

/- Canonical stack state between macro steps of `EmitGrid`. -/
def st (x : List Bool) (n m cols cur other kVal : ℕ) (eout nout : List Bool) : ∀ k, List (Γ k)
  | .X => x
  | .nCnt => cnt U n
  | .mCnt => cnt U m
  | .cols => cnt U cols
  | .cur => cnt U cur
  | .other => cnt U other
  | .kCnt => cnt U kVal
  | .tmp => []
  | .fbuf => []
  | .edge k => match k with | .output => eout | _ => []
  | .num k => match k with | .O => nout | _ => []

private theorem bitEncode_cons_edge (e : ℕ × ℕ) (es : List (ℕ × ℕ)) :
    bitEncode (e :: es) = delimit (bitEncode e) ++ bitEncode es := rfl

private theorem bitEncode_instance_eq (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) :
    bitEncode ((n, es, k) : DominatingSetInstance) =
      delimit (encodeNat n) ++ delimit (bitEncode es) ++ encodeNat k := by
  change delimit (encodeNat n) ++ (delimit (bitEncode es) ++ encodeNat k) = _
  rw [List.append_assoc]

/-! #### 1. Running any single offset-edge site -/

private theorem run_site (s : Site) (x : List Bool) (n m cols cur other kVal : ℕ)
    (eout nout : List Bool) (v : Bool) :
    let u := cur + (siteOffsets s).1
    let w := (if siteUseOther s then other else cur) + (siteOffsets s).2
    ∃ v', RunLe prog (720 * (u + w) + 630)
      ⟨some (.emit s .copyA), v, st x n m cols cur other kVal eout nout⟩
      ⟨some (siteNext s), v',
        st x n m cols cur other kVal (delimit (bitEncode (u, w)) ++ eout) nout⟩ := by
  intro u w
  set S0 := st x n m cols cur other kVal eout nout
  -- copyA
  have r1 := xfer_run (M := prog) (self := .emit s .copyA) (next := .emit s .restA) (k := K.cur)
    (ps := [⟨K.edge (.local .A), U⟩, ⟨K.tmp, U⟩]) rfl (by simp [List.NodupKeys]) (by decide)
    U cur v S0 rfl
  set S1 := addU [⟨K.edge (.local .A), U⟩, ⟨K.tmp, U⟩] cur (update S0 K.cur [])
  -- restA
  have hS1_tmp : S1 K.tmp = cnt U cur := by simp [S1, S0, st, addU]
  have r2 := xfer_run (M := prog) (self := .emit s .restA) (next := .emit s .addA) (k := K.tmp)
    (ps := [⟨K.cur, U⟩]) rfl (by simp [List.NodupKeys]) (by decide) U cur (Flag.tag false) S1
    hS1_tmp
  set S2 := addU [⟨K.cur, U⟩] cur (update S1 K.tmp [])
  -- addA
  have r3 := emit_run (M := prog) (self := .emit s .addA) (next := .emit s .copyB)
    (k := K.edge (.local .A)) (xs := cnt U (siteOffsets s).1) rfl (Flag.tag false) S2
  set S3 := update S2 (K.edge (.local .A))
    ((cnt U (siteOffsets s).1).reverse ++ S2 (K.edge (.local .A)))
  have hS3_eq : ∀ k : K, S3 k = match k with
      | .edge (.local .A) => cnt U u
      | k' => S0 k' := by
    intro k
    cases k with
    | edge ek =>
      cases ek with
      | «local» lk =>
        cases lk with
        | A =>
          have h2 : S2 (K.edge (.local .A)) = cnt U cur := by simp [S2, S1, S0, st, addU]
          simp only [S3, update_self, h2, List.reverse_replicate, cnt_add, u, Nat.add_comm]
        | _ => simp [S3, S2, S1, S0, st, addU]
      | _ => simp [S3, S2, S1, S0, st, addU]
    | _ => simp [S3, S2, S1, S0, st, addU]
  -- copyB, restB, addB
  have hB : ∃ v6 S6, Run prog (2 * (if siteUseOther s then other else cur) + 3)
      ⟨some (.emit s .copyB), Flag.tag false, S3⟩
      ⟨some (.emit s (.run (.code false (.emit .hv)))), v6, S6⟩ ∧
      ∀ k : K, S6 k = match k with
        | .edge (.local .A) => cnt U u
        | .edge .second => cnt U w
        | k' => S0 k' := by
    cases hs : siteUseOther s with
    | true =>
      have h3o : S3 K.other = cnt U other := by rw [hS3_eq]; rfl
      have r4 := xfer_run (M := prog) (self := .emit s .copyB) (next := .emit s .restB)
        (k := K.other) (ps := [⟨K.edge .second, U⟩, ⟨K.tmp, U⟩]) (by simp [prog, hs])
        (by simp [List.NodupKeys]) (by decide) U other (Flag.tag false) S3 h3o
      set S4 := addU [⟨K.edge .second, U⟩, ⟨K.tmp, U⟩] other (update S3 K.other [])
      have h4t : S4 K.tmp = cnt U other := by simp [S4, addU, hS3_eq, S0, st]
      have r5 := xfer_run (M := prog) (self := .emit s .restB) (next := .emit s .addB)
        (k := K.tmp) (ps := [⟨K.other, U⟩]) (by simp [prog, hs])
        (by simp [List.NodupKeys]) (by decide) U other (Flag.tag false) S4 h4t
      set S5 := addU [⟨K.other, U⟩] other (update S4 K.tmp [])
      have r6 := emit_run (M := prog) (self := .emit s .addB)
        (next := .emit s (.run (.code false (.emit .hv))))
        (k := K.edge .second) (xs := cnt U (siteOffsets s).2) rfl (Flag.tag false) S5
      refine ⟨Flag.tag false, _, ((r4.trans r5).trans r6).of_eq (by simp; omega), fun k => ?_⟩
      cases k with
      | edge ek =>
        cases ek with
        | second =>
          have h5 : S5 (K.edge .second) = cnt U other := by simp [S5, S4, addU, hS3_eq, S0, st]
          simp only [update_self, h5, List.reverse_replicate, cnt_add, w, hs, ↓reduceIte,
            Nat.add_comm]
        | «local» lk =>
          cases lk with
          | A => simp [S5, S4, addU, hS3_eq]
          | _ => simp [S5, S4, addU, hS3_eq]
        | _ => simp [S5, S4, addU, hS3_eq]
      | _ => simp [S5, S4, addU, hS3_eq, S0, st]
    | false =>
      have h3c : S3 K.cur = cnt U cur := by rw [hS3_eq]; rfl
      have r4 := xfer_run (M := prog) (self := .emit s .copyB) (next := .emit s .restB)
        (k := K.cur) (ps := [⟨K.edge .second, U⟩, ⟨K.tmp, U⟩]) (by simp [prog, hs])
        (by simp [List.NodupKeys]) (by decide) U cur (Flag.tag false) S3 h3c
      set S4 := addU [⟨K.edge .second, U⟩, ⟨K.tmp, U⟩] cur (update S3 K.cur [])
      have h4t : S4 K.tmp = cnt U cur := by simp [S4, addU, hS3_eq, S0, st]
      have r5 := xfer_run (M := prog) (self := .emit s .restB) (next := .emit s .addB)
        (k := K.tmp) (ps := [⟨K.cur, U⟩]) (by simp [prog, hs])
        (by simp [List.NodupKeys]) (by decide) U cur (Flag.tag false) S4 h4t
      set S5 := addU [⟨K.cur, U⟩] cur (update S4 K.tmp [])
      have r6 := emit_run (M := prog) (self := .emit s .addB)
        (next := .emit s (.run (.code false (.emit .hv))))
        (k := K.edge .second) (xs := cnt U (siteOffsets s).2) rfl (Flag.tag false) S5
      refine ⟨Flag.tag false, _, ((r4.trans r5).trans r6).of_eq (by simp; omega), fun k => ?_⟩
      cases k with
      | edge ek =>
        cases ek with
        | second =>
          have h5 : S5 (K.edge .second) = cnt U cur := by simp [S5, S4, addU, hS3_eq, S0, st]
          simp only [update_self, h5, List.reverse_replicate, cnt_add, w, hs, Bool.false_eq_true,
            ↓reduceIte, Nat.add_comm]
        | «local» lk =>
          cases lk with
          | A => simp [S5, S4, addU, hS3_eq]
          | _ => simp [S5, S4, addU, hS3_eq]
        | _ => simp [S5, S4, addU, hS3_eq]
      | _ => simp [S5, S4, addU, hS3_eq, S0, st]
  obtain ⟨v6, S6, rB, hS6_eq⟩ := hB
  -- Embed EmitEdge.run
  let EIn : ∀ k, List (EmitEdge.Γ k) := fun k => S6 (.edge k)
  have hag : Agree edgeEmb EIn S6 := by
    intro k; exact (List.map_id' _).symm
  obtain ⟨v', R, r7, hRo, hRA, hR2, hRH, hRT, hRX, hRO, hRb, hRrest⟩ :=
    EmitEdge.run u w eout v6 EIn
      (by simp [EIn, hS6_eq]) (by simp [EIn, hS6_eq])
      (by simp [EIn, hS6_eq, S0, st]) (by simp [EIn, hS6_eq, S0, st])
      (by simp [EIn, hS6_eq, S0, st]) (by simp [EIn, hS6_eq, S0, st])
      (by simp [EIn, hS6_eq, S0, st]) (by simp [EIn, hS6_eq, S0, st])
  obtain ⟨T, r7', hTa, hTf⟩ := runLe_embed (edgeRedirect s) (embeds_edge s) r7 hag
  have hT_eq : T = st x n m cols cur other kVal (delimit (bitEncode (u, w)) ++ eout) nout := by
    funext k
    cases k with
    | edge ek =>
      have ha' : T (.edge ek) = R ek := (hTa ek).trans (List.map_id' _)
      rw [ha']
      cases ek with
      | output => exact hRo
      | second => exact hR2
      | buffer => exact hRb
      | «local» lk =>
        cases lk with
        | A => exact hRA
        | H => exact hRH
        | T => exact hRT
        | X => exact hRX
        | O => exact hRO
        | _ => rw [hRrest _ (by decide) (by decide) (by decide) (by decide) (by decide)]
               simp [EIn, hS6_eq, S0, st]
    | X | nCnt | mCnt | cols | cur | other | kCnt | tmp | fbuf | num _ =>
      rw [hTf _ (fun _ h => by cases h), hS6_eq]
      rfl
  rw [hT_eq] at r7'
  have hpre := ((r1.trans r2).trans r3).trans rB
  refine ⟨v', ((hpre.le le_rfl).trans r7').mono ?_⟩
  dsimp only [u, w]
  cases siteUseOther s <;> omega

/-! #### 2. Running `varList` and `tileList` -/

private theorem run_varList (x : List Bool) (n m cols cur other kVal : ℕ)
    (nout : List Bool) :
    ∀ (k : ℕ), k ≤ varEdges.length → ∀ (acc : List (ℕ × ℕ)) (v : Bool),
    let rem := varEdges.drop k
    ∃ v', RunLe prog (rem.length * (720 * (2 * cur + 2 * varV) + 630))
      ⟨some (if h : k < varEdges.length then .emit (.varList ⟨k, h⟩) .copyA
        else .emit .varPos .copyA), v, st x n m cols cur other kVal (bitEncode acc) nout⟩
      ⟨some (.emit .varPos .copyA), v',
        st x n m cols cur other kVal (bitEncode ((shiftEdges cur rem).reverse ++ acc)) nout⟩ := by
  intro k
  induction hlen : varEdges.length - k generalizing k with
  | zero =>
    intro _hk acc v
    have heq : k = varEdges.length := by omega
    subst heq
    simp only [lt_irrefl, ↓reduceDIte, List.drop_length, shiftEdges, List.map_nil,
      List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_mul]
    exact ⟨v, (Run.zero _).le le_rfl⟩
  | succ d ih =>
    intro hk acc v
    have hlt : k < varEdges.length := by omega
    simp only [hlt, ↓reduceDIte]
    have hdrop : varEdges.drop k = varEdges[k] :: varEdges.drop (k + 1) :=
      List.drop_eq_getElem_cons hlt
    obtain ⟨v1, hr1⟩ :=
      run_site (.varList ⟨k, hlt⟩) x n m cols cur other kVal (bitEncode acc) nout v
    simp only [siteUseOther, siteOffsets, siteNext, Bool.false_eq_true, ↓reduceIte] at hr1
    rw [← bitEncode_cons_edge] at hr1
    have hvalid := varEdges_valid varEdges[k] (List.getElem_mem hlt)
    obtain ⟨v2, hr2⟩ := ih (k + 1) (by omega) (by omega)
      ((cur + varEdges[k].1, cur + varEdges[k].2) :: acc) v1
    have hacc : (shiftEdges cur (varEdges.drop (k + 1))).reverse ++
        (cur + varEdges[k].1, cur + varEdges[k].2) :: acc =
        (shiftEdges cur (varEdges.drop k)).reverse ++ acc := by
      unfold shiftEdges
      rw [hdrop, List.map_cons, List.reverse_cons, List.append_assoc]
      rfl
    rw [hacc] at hr2
    refine ⟨v2, (hr1.trans hr2).mono ?_⟩
    rw [hdrop, List.length_cons, Nat.succ_mul]
    have h1 : cur + varEdges[k].1 + (cur + varEdges[k].2) ≤ 2 * cur + 2 * varV := by omega
    nlinarith

private theorem run_tileList (x : List Bool) (n m cols cur other kVal : ℕ)
    (nout : List Bool) :
    ∀ (k : ℕ), k ≤ tileBaseEdges.length → ∀ (acc : List (ℕ × ℕ)) (v : Bool),
    let rem := tileBaseEdges.drop k
    ∃ v', RunLe prog (rem.length * (720 * (2 * cur + 2 * tileV) + 630))
      ⟨some (if h : k < tileBaseEdges.length then .emit (.tileList ⟨k, h⟩) .copyA
        else .tileCheckOr), v, st x n m cols cur other kVal (bitEncode acc) nout⟩
      ⟨some .tileCheckOr, v',
        st x n m cols cur other kVal (bitEncode ((shiftEdges cur rem).reverse ++ acc)) nout⟩ := by
  intro k
  induction hlen : tileBaseEdges.length - k generalizing k with
  | zero =>
    intro _hk acc v
    have heq : k = tileBaseEdges.length := by omega
    subst heq
    simp only [lt_irrefl, ↓reduceDIte, List.drop_length, shiftEdges, List.map_nil,
      List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_mul]
    exact ⟨v, (Run.zero _).le le_rfl⟩
  | succ d ih =>
    intro hk acc v
    have hlt : k < tileBaseEdges.length := by omega
    simp only [hlt, ↓reduceDIte]
    have hdrop : tileBaseEdges.drop k = tileBaseEdges[k] :: tileBaseEdges.drop (k + 1) :=
      List.drop_eq_getElem_cons hlt
    obtain ⟨v1, hr1⟩ :=
      run_site (.tileList ⟨k, hlt⟩) x n m cols cur other kVal (bitEncode acc) nout v
    simp only [siteUseOther, siteOffsets, siteNext, Bool.false_eq_true, ↓reduceIte] at hr1
    rw [← bitEncode_cons_edge] at hr1
    have hvalid := tileAllEdges_valid tileBaseEdges[k]
      (List.mem_append_left _ (List.getElem_mem hlt))
    obtain ⟨v2, hr2⟩ := ih (k + 1) (by omega) (by omega)
      ((cur + tileBaseEdges[k].1, cur + tileBaseEdges[k].2) :: acc) v1
    have hacc : (shiftEdges cur (tileBaseEdges.drop (k + 1))).reverse ++
        (cur + tileBaseEdges[k].1, cur + tileBaseEdges[k].2) :: acc =
        (shiftEdges cur (tileBaseEdges.drop k)).reverse ++ acc := by
      unfold shiftEdges
      rw [hdrop, List.map_cons, List.reverse_cons, List.append_assoc]
      rfl
    rw [hacc] at hr2
    refine ⟨v2, (hr1.trans hr2).mono ?_⟩
    rw [hdrop, List.length_cons, Nat.succ_mul]
    have h1 : cur + tileBaseEdges[k].1 + (cur + tileBaseEdges[k].2) ≤ 2 * cur + 2 * tileV := by
      omega
    nlinarith

/-! #### 3. Initialization, variable loop, row loop, and full grid loop -/

private theorem run_initVar (x : List Bool) (m : ℕ) :
    ∀ (k other cols t : ℕ) (v : Bool),
    Run prog (k + 1)
      ⟨some .initVar, v, update (st x k m cols 0 other 0 [] []) K.tmp (cnt U t)⟩
      ⟨some .restNInit, false,
        update (st x 0 m (cols + k) 0 (other + k * varV) 0 [] []) K.tmp (cnt U (t + k))⟩ := by
  intro k
  induction k with
  | zero =>
    intro other cols t v
    refine Run.single ?_
    simp only [prog, TM2.stepAux, update_of_ne (by decide : K.nCnt ≠ K.tmp), st, cnt_zero,
      List.head?_nil, Option.isSome_none, id_eq, Bool.cond_false, List.tail_nil, Nat.add_zero,
      Nat.zero_mul]
    congr 1; funext j; cases j <;> simp [st]
  | succ k ih =>
    intro other cols t v
    have h1 : Run prog 1
        ⟨some .initVar, v, update (st x (k + 1) m cols 0 other 0 [] []) K.tmp (cnt U t)⟩
        ⟨some .initVar, true,
          update (st x k m (cols + 1) 0 (other + varV) 0 [] []) K.tmp (cnt U (t + 1))⟩ := by
      refine Run.single ?_
      simp only [prog, TM2.stepAux, update_of_ne (by decide : K.nCnt ≠ K.tmp), st]
      rw [cnt_succ U k]
      simp only [List.head?_cons, Option.isSome_some, id_eq, Bool.cond_true, List.tail_cons,
        stepAux_pushList, TM2.stepAux]
      congr 1; funext j
      cases j <;> simp only [st, update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
        List.reverse_replicate, cnt_add]
      · rfl
      · rw [Nat.add_comm]
      · rfl
    have hcfg : (⟨some .restNInit, false,
          update (st x 0 m (cols + 1 + k) 0 (other + varV + k * varV) 0 [] [])
            K.tmp (cnt U (t + 1 + k))⟩ : TM2.Cfg Γ Lab Bool) =
        ⟨some .restNInit, false,
          update (st x 0 m (cols + (k + 1)) 0 (other + (k + 1) * varV) 0 [] [])
            K.tmp (cnt U (t + (k + 1)))⟩ := by
      have h1 : cols + 1 + k = cols + (k + 1) := by omega
      have h2 : other + varV + k * varV = other + (k + 1) * varV := by ring
      have h3 : t + 1 + k = t + (k + 1) := by omega
      rw [h1, h2, h3]
    exact hcfg ▸ (h1.trans (ih (other + varV) (cols + 1) (t + 1) true)).of_eq (by omega)

private theorem run_loadCols (x : List Bool) (m cur other kVal : ℕ) (eout : List Bool) :
    ∀ (k cols t : ℕ) (v : Bool),
    Run prog (k + 1)
      ⟨some .loadCols, v, update (st x k m cols cur other kVal eout []) K.tmp (cnt U t)⟩
      ⟨some .restNRow, false,
        update (st x 0 m (cols + 2 * k) cur other kVal eout []) K.tmp (cnt U (t + k))⟩ := by
  intro k
  induction k with
  | zero =>
    intro cols t v
    refine Run.single ?_
    simp only [prog, TM2.stepAux, update_of_ne (by decide : K.nCnt ≠ K.tmp), st, cnt_zero,
      List.head?_nil, Option.isSome_none, id_eq, Bool.cond_false, List.tail_nil, Nat.mul_zero,
      Nat.add_zero]
    congr 1; funext j; cases j <;> simp [st]
  | succ k ih =>
    intro cols t v
    have h1 : Run prog 1
        ⟨some .loadCols, v, update (st x (k + 1) m cols cur other kVal eout []) K.tmp (cnt U t)⟩
        ⟨some .loadCols, true,
          update (st x k m (cols + 2) cur other kVal eout []) K.tmp (cnt U (t + 1))⟩ := by
      refine Run.single ?_
      simp only [prog, TM2.stepAux, update_of_ne (by decide : K.nCnt ≠ K.tmp), st, cnt_succ,
        List.head?_cons, Option.isSome_some, id_eq, Bool.cond_true, List.tail_cons]
      congr 1; funext j
      cases j <;> simp [st, cnt_succ]
    have hcfg : (⟨some .restNRow, false,
          update (st x 0 m (cols + 2 + 2 * k) cur other kVal eout [])
            K.tmp (cnt U (t + 1 + k))⟩ : TM2.Cfg Γ Lab Bool) =
        ⟨some .restNRow, false,
          update (st x 0 m (cols + 2 * (k + 1)) cur other kVal eout [])
            K.tmp (cnt U (t + (k + 1)))⟩ := by
      have h1 : cols + 2 + 2 * k = cols + 2 * (k + 1) := by omega
      have h2 : t + 1 + k = t + (k + 1) := by omega
      rw [h1, h2]
    exact hcfg ▸ (h1.trans (ih (cols + 2) (t + 1) true)).of_eq (by omega)

private theorem run_varLoop (x : List Bool) (n m : ℕ) :
    ∀ (rem j : ℕ), j + rem = n → ∀ (acc : List (ℕ × ℕ)) (v : Bool),
    let B := 720 * (2 * (n * varV + 2 * n * tileV) + 2 * tileV + 2 * varV) + 630
    ∃ v', RunLe prog (rem * (50 * B + 2) + 1)
      ⟨some .varHead, v,
        st x n m rem (varBase j) (n * varV + 2 * j * tileV) (j * varK) (bitEncode acc) []⟩
      ⟨some .rowHead, v',
        st x n m 0 (n * varV) (n * varV + 2 * n * tileV) (n * varK)
          (bitEncode (varLoopEdges n n [] |> fun _ =>
            (List.range' j rem).foldl (fun a k => varBlockEdges n k ++ a) acc)) []⟩ := by
  intro rem
  induction rem with
  | zero =>
    intro j _hj acc v
    have hjn : j = n := by omega
    rw [hjn]
    refine ⟨false, (decr_run_zero (M := prog) (self := .varHead) (ifZero := .rowHead)
      (ifPos := .emit (.varList ⟨0, by decide⟩) .copyA) (k := K.cols) rfl v
      (S := st x n m 0 (varBase n) (n * varV + 2 * n * tileV) (n * varK) (bitEncode acc) [])
      rfl).le (by omega)⟩
  | succ rem ih =>
    intro j hj acc v
    set B := 720 * (2 * (n * varV + 2 * n * tileV) + 2 * tileV + 2 * varV) + 630
    have hdec : Run prog 1
        ⟨some .varHead, v,
          st x n m (rem + 1) (varBase j) (n * varV + 2 * j * tileV) (j * varK) (bitEncode acc) []⟩
        ⟨some (.emit (.varList ⟨0, by decide⟩) .copyA), true,
          st x n m rem (varBase j) (n * varV + 2 * j * tileV) (j * varK) (bitEncode acc) []⟩ := by
      have hd := decr_run_cnt (M := prog) (self := .varHead) (ifZero := .rowHead)
        (ifPos := .emit (.varList ⟨0, by decide⟩) .copyA) (k := K.cols) (u := U) rfl v
        (S := st x n m (rem + 1) (varBase j) (n * varV + 2 * j * tileV) (j * varK)
          (bitEncode acc) []) rfl
      have hcfg : update (st x n m (rem + 1) (varBase j) (n * varV + 2 * j * tileV) (j * varK)
          (bitEncode acc) []) K.cols (cnt U rem) =
          st x n m rem (varBase j) (n * varV + 2 * j * tileV) (j * varK) (bitEncode acc) [] := by
        funext k; cases k <;> simp [st]
      exact hcfg ▸ hd
    obtain ⟨v1, hlist⟩ := run_varList x n m rem (varBase j) (n * varV + 2 * j * tileV) (j * varK)
      [] 0 (Nat.zero_le _) acc true
    simp only [show 0 < varEdges.length by decide, ↓reduceDIte, List.drop_zero] at hlist
    obtain ⟨v2, hpos⟩ := run_site .varPos x n m rem (varBase j) (n * varV + 2 * j * tileV)
      (j * varK) (bitEncode ((shiftEdges (varBase j) varEdges).reverse ++ acc)) [] v1
    simp only [siteUseOther, siteOffsets, siteNext, ↓reduceIte] at hpos
    rw [← bitEncode_cons_edge] at hpos
    obtain ⟨v3, hneg⟩ := run_site .varNeg x n m rem (varBase j) (n * varV + 2 * j * tileV)
      (j * varK) (bitEncode ((varBase j + vPosOut, n * varV + 2 * j * tileV + tInV) ::
        ((shiftEdges (varBase j) varEdges).reverse ++ acc))) [] v2
    simp only [siteUseOther, siteOffsets, siteNext, ↓reduceIte] at hneg
    rw [← bitEncode_cons_edge] at hneg
    have hblk : (varBase j + vNegOut, n * varV + 2 * j * tileV + (tileV + tInV)) ::
        (varBase j + vPosOut, n * varV + 2 * j * tileV + tInV) ::
        ((shiftEdges (varBase j) varEdges).reverse ++ acc) = varBlockEdges n j ++ acc := by
      simp [varBlockEdges, Nat.add_assoc]
    rw [hblk] at hneg
    have hstep : Run prog 1
        ⟨some .varStep, v3,
          st x n m rem (varBase j) (n * varV + 2 * j * tileV) (j * varK)
            (bitEncode (varBlockEdges n j ++ acc)) []⟩
        ⟨some .varHead, v3,
          st x n m rem (varBase (j + 1)) (n * varV + 2 * (j + 1) * tileV) ((j + 1) * varK)
            (bitEncode (varBlockEdges n j ++ acc)) []⟩ := by
      refine Run.single ?_
      simp only [prog, TM2.stepAux, stepAux_pushList]
      congr 1; funext k
      cases k <;> simp only [st, update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
        List.reverse_replicate, cnt_add]
      · congr 1; dsimp only [varBase]; ring
      · congr 1; ring
      · congr 1; ring
    obtain ⟨v4, hrec⟩ := ih (j + 1) (by omega) (varBlockEdges n j ++ acc) v3
    have hfold : (List.range' (j + 1) rem).foldl (fun a k => varBlockEdges n k ++ a)
        (varBlockEdges n j ++ acc) =
        (List.range' j (rem + 1)).foldl (fun a k => varBlockEdges n k ++ a) acc := by
      rw [List.range'_succ, List.foldl_cons]
    rw [hfold] at hrec
    refine ⟨v4, (((((hdec.le le_rfl).trans hlist).trans hpos).trans hneg).trans
      (hstep.le le_rfl)).trans hrec |>.mono ?_⟩
    have hjle : varBase j ≤ n * varV := Nat.mul_le_mul_right _ (by omega)
    have hoth : n * varV + 2 * j * tileV ≤ n * varV + 2 * n * tileV := by
      have : 2 * j * tileV ≤ 2 * n * tileV := Nat.mul_le_mul_right _ (by omega)
      omega
    have hvl : varEdges.length = 47 := by decide
    have h1 : 720 * (2 * varBase j + 2 * varV) + 630 ≤ B := by dsimp only [B]; omega
    have h2 : 720 * (varBase j + vPosOut + (n * varV + 2 * j * tileV + tInV)) + 630 ≤ B := by
      dsimp only [B, vPosOut, tInV, varV, tileV] at hjle hoth ⊢; omega
    have h3 : 720 * (varBase j + vNegOut + (n * varV + 2 * j * tileV + (tileV + tInV))) + 630 ≤
        B := by
      dsimp only [B, vNegOut, tInV, varV, tileV] at hjle hoth ⊢; omega
    rw [hvl]
    nlinarith

private theorem foldl_range'_varLoopEdges (n : ℕ) :
    (List.range' 0 n).foldl (fun a k => varBlockEdges n k ++ a) [] = varLoopEdges n n [] := by
  suffices h : ∀ k acc, (List.range' 0 k).foldl (fun a j => varBlockEdges n j ++ a) acc =
      varLoopEdges n k acc by
    exact h n []
  intro k
  induction k with
  | zero => intro acc; rfl
  | succ k ih =>
    intro acc
    rw [List.range'_concat, Nat.zero_add, List.foldl_append,
      List.foldl_cons, List.foldl_nil, varLoopEdges, ih]
    simp

private theorem run_rowLoop (m n i : ℕ) (hi : i < m) :
    ∀ (rem c : ℕ), c + rem = 2 * n → ∀ (bits : List Bool) (acc : List (ℕ × ℕ)) (v : Bool),
    let B := 720 * (2 * totalVerts (m + 1) n + 4 * tileV) + 630
    ∃ v', RunLe prog (rem * (106 * B + 5) + 1)
      ⟨some .tileHead, v,
        st bits n (m - 1 - i) rem (tileBase n i c) (tileBase n (i + 1) c)
          (n * varK + (i * (2 * n) + c) * tileK) (bitEncode acc) []⟩
      ⟨some .rowHead, v',
        st (rowLoopEdges m n i c rem bits acc).2 n (m - 1 - i) 0
          (tileBase n (i + 1) 0) (tileBase n (i + 2) 0)
          (n * varK + ((i + 1) * (2 * n)) * tileK)
          (bitEncode (rowLoopEdges m n i c rem bits acc).1) []⟩ := by
  intro rem
  induction rem with
  | zero =>
    intro c hc bits acc v
    have hce : c = 2 * n := by omega
    subst hce
    have hd := decr_run_zero (M := prog) (self := .tileHead) (ifZero := .rowHead)
      (ifPos := .emit (.tileList ⟨0, by decide⟩) .copyA) (k := K.cols) rfl v
      (S := st bits n (m - 1 - i) 0 (tileBase n i (2 * n)) (tileBase n (i + 1) (2 * n))
        (n * varK + (i * (2 * n) + 2 * n) * tileK) (bitEncode acc) []) rfl
    have hcfg : (⟨some .rowHead, Flag.tag false,
          st bits n (m - 1 - i) 0 (tileBase n i (2 * n)) (tileBase n (i + 1) (2 * n))
            (n * varK + (i * (2 * n) + 2 * n) * tileK) (bitEncode acc) []⟩ :
        TM2.Cfg Γ Lab Bool) =
        ⟨some .rowHead, false,
          st (rowLoopEdges m n i (2 * n) 0 bits acc).2 n (m - 1 - i) 0
            (tileBase n (i + 1) 0) (tileBase n (i + 2) 0)
            (n * varK + ((i + 1) * (2 * n)) * tileK)
            (bitEncode (rowLoopEdges m n i (2 * n) 0 bits acc).1) []⟩ := by
      simp only [rowLoopEdges, Flag.tag]
      congr 1; funext k
      cases k <;> simp only [st]
      · congr 1; dsimp only [tileBase]; ring
      · congr 1; dsimp only [tileBase]; ring
      · congr 1; ring
    exact ⟨false, (hcfg ▸ hd).le (by omega)⟩
  | succ rem ih =>
    intro c hc bits acc v
    set B := 720 * (2 * totalVerts (m + 1) n + 4 * tileV) + 630
    set tb := tileBase n i c
    set up := tileBase n (i + 1) c
    set kv := n * varK + (i * (2 * n) + c) * tileK
    have htb_le : tb ≤ totalVerts (m + 1) n := by
      have hidx : i * (2 * n) + c ≤ (m + 1) * (2 * n) := by
        have : (i + 1) * (2 * n) ≤ (m + 1) * (2 * n) := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      have : (i * (2 * n) + c) * tileV ≤ (m + 1) * (2 * n) * tileV := Nat.mul_le_mul_right _ hidx
      dsimp only [tb, tileBase, totalVerts]; omega
    have hup_le : up ≤ totalVerts (m + 1) n := by
      have hidx : (i + 1) * (2 * n) + c ≤ (m + 1) * (2 * n) := by
        have : (i + 2) * (2 * n) ≤ (m + 1) * (2 * n) := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      have : ((i + 1) * (2 * n) + c) * tileV ≤ (m + 1) * (2 * n) * tileV :=
        Nat.mul_le_mul_right _ hidx
      dsimp only [up, tileBase, totalVerts]; omega
    have hdec : Run prog 1
        ⟨some .tileHead, v, st bits n (m - 1 - i) (rem + 1) tb up kv (bitEncode acc) []⟩
        ⟨some (.emit (.tileList ⟨0, by decide⟩) .copyA), true,
          st bits n (m - 1 - i) rem tb up kv (bitEncode acc) []⟩ := by
      have hd := decr_run_cnt (M := prog) (self := .tileHead) (ifZero := .rowHead)
        (ifPos := .emit (.tileList ⟨0, by decide⟩) .copyA) (k := K.cols) (u := U) rfl v
        (S := st bits n (m - 1 - i) (rem + 1) tb up kv (bitEncode acc) []) rfl
      have hcfg : update (st bits n (m - 1 - i) (rem + 1) tb up kv (bitEncode acc) [])
          K.cols (cnt U rem) = st bits n (m - 1 - i) rem tb up kv (bitEncode acc) [] := by
        funext k; cases k <;> simp [st]
      exact hcfg ▸ hd
    obtain ⟨v1, hlist⟩ := run_tileList bits n (m - 1 - i) rem tb up kv [] 0 (Nat.zero_le _) acc true
    simp only [show 0 < tileBaseEdges.length by decide, ↓reduceDIte, List.drop_zero] at hlist
    set e0 := (shiftEdges tb tileBaseEdges).reverse
    -- Check OR flag
    let isOr := bits.headD false
    set e1 := if isOr then (tb + tileOrEdge.1, tb + tileOrEdge.2) :: e0 else e0
    have hOr : ∃ v2, RunLe prog (B + 1)
        ⟨some .tileCheckOr, v1, st bits n (m - 1 - i) rem tb up kv (bitEncode (e0 ++ acc)) []⟩
        ⟨some .tileCheckRight, v2,
          st bits.tail n (m - 1 - i) rem tb up kv (bitEncode (e1 ++ acc)) []⟩ := by
      have hpop : Run prog 1
          ⟨some .tileCheckOr, v1, st bits n (m - 1 - i) rem tb up kv (bitEncode (e0 ++ acc)) []⟩
          ⟨some (if isOr then .emit .tileOr .copyA else .tileCheckRight), isOr,
            st bits.tail n (m - 1 - i) rem tb up kv (bitEncode (e0 ++ acc)) []⟩ := by
        refine Run.single ?_
        cases bits with
        | nil =>
          simp only [prog, TM2.stepAux, st, isOr, List.headD_nil, List.head?_nil,
            Option.getD_none, id_eq, Bool.cond_false, List.tail_nil, Bool.false_eq_true, ↓reduceIte]
          congr 1; funext k; cases k <;> rfl
        | cons b bs =>
          cases b <;>
            (simp only [prog, TM2.stepAux, st, isOr, List.headD_cons, List.head?_cons,
              Option.getD_some, id_eq, Bool.cond_true, Bool.cond_false, List.tail_cons,
              ↓reduceIte, Bool.false_eq_true]
             congr 1; funext k; cases k <;> rfl)
      cases h : isOr with
      | false =>
        have he1 : e1 = e0 := by simp [e1, h]
        rw [he1]; simp only [h, Bool.false_eq_true, ↓reduceIte] at hpop
        exact ⟨false, hpop.le (by omega)⟩
      | true =>
        have he1 : e1 = (tb + tileOrEdge.1, tb + tileOrEdge.2) :: e0 := by simp [e1, h]
        rw [he1]; simp only [h, ↓reduceIte] at hpop
        obtain ⟨v2, hs⟩ := run_site .tileOr bits.tail n (m - 1 - i) rem tb up kv
          (bitEncode (e0 ++ acc)) [] true
        simp only [siteUseOther, siteOffsets, siteNext, Bool.false_eq_true, ↓reduceIte] at hs
        rw [← bitEncode_cons_edge] at hs
        refine ⟨v2, ((hpop.le le_rfl).trans hs).mono ?_⟩
        dsimp only [B, tileOrEdge, tileV] at htb_le ⊢; omega
    obtain ⟨v2, hOrRun⟩ := hOr
    -- Check Right flag (rem > 0 ↔ c + 1 < 2 * n)
    set e2 := if c + 1 < 2 * n then
        (tb + tOutH, tb + tileV + tInH) :: (tb + tileRightEdge.1, tb + tileRightEdge.2) :: e1
      else e1
    have hRight : ∃ v3, RunLe prog (2 * B + 1)
        ⟨some .tileCheckRight, v2,
          st bits.tail n (m - 1 - i) rem tb up kv (bitEncode (e1 ++ acc)) []⟩
        ⟨some .tileCheckVert, v3,
          st bits.tail n (m - 1 - i) rem tb up kv (bitEncode (e2 ++ acc)) []⟩ := by
      cases rem with
      | zero =>
        have hnc : ¬ c + 1 < 2 * n := by omega
        have he2 : e2 = e1 := by simp [e2, hnc]
        rw [he2]
        refine ⟨false, (Run.single ?_).le (by omega)⟩
        simp [prog, TM2.stepAux, st]
      | succ rem' =>
        have hcn : c + 1 < 2 * n := by omega
        have he2 : e2 = (tb + tOutH, tb + tileV + tInH) ::
            (tb + tileRightEdge.1, tb + tileRightEdge.2) :: e1 := by simp [e2, hcn]
        rw [he2]
        have hpeek : Run prog 1
            ⟨some .tileCheckRight, v2,
              st bits.tail n (m - 1 - i) (rem' + 1) tb up kv (bitEncode (e1 ++ acc)) []⟩
            ⟨some (.emit .tileRight .copyA), true,
              st bits.tail n (m - 1 - i) (rem' + 1) tb up kv (bitEncode (e1 ++ acc)) []⟩ := by
          refine Run.single ?_
          simp [prog, TM2.stepAux, st, cnt_succ]
        obtain ⟨va, hra⟩ := run_site .tileRight bits.tail n (m - 1 - i) (rem' + 1) tb up kv
          (bitEncode (e1 ++ acc)) [] true
        simp only [siteUseOther, siteOffsets, siteNext, Bool.false_eq_true, ↓reduceIte] at hra
        rw [← bitEncode_cons_edge] at hra
        obtain ⟨vb, hrb⟩ := run_site .tileHoriz bits.tail n (m - 1 - i) (rem' + 1) tb up kv
          (bitEncode ((tb + tileRightEdge.1, tb + tileRightEdge.2) :: (e1 ++ acc))) [] va
        simp only [siteUseOther, siteOffsets, siteNext, Bool.false_eq_true, ↓reduceIte] at hrb
        rw [← bitEncode_cons_edge] at hrb
        have hcons : (tb + tOutH, tb + (tileV + tInH)) ::
            (tb + tileRightEdge.1, tb + tileRightEdge.2) :: (e1 ++ acc) =
            ((tb + tOutH, tb + tileV + tInH) ::
              (tb + tileRightEdge.1, tb + tileRightEdge.2) :: e1) ++ acc := by
          simp [Nat.add_assoc]
        rw [hcons] at hrb
        refine ⟨vb, (((hpeek.le le_rfl).trans hra).trans hrb).mono ?_⟩
        have ha1 : 720 * (tb + tileRightEdge.1 + (tb + tileRightEdge.2)) + 630 ≤ B := by
          dsimp only [B, tileRightEdge, tileV] at htb_le ⊢; omega
        have ha2 : 720 * (tb + tOutH + (tb + (tileV + tInH))) + 630 ≤ B := by
          dsimp only [B, tOutH, tInH, tileV] at htb_le ⊢; omega
        have ha1' : 720 * (tb + 15 + (tb + 34)) + 630 ≤ B := ha1
        linarith
    obtain ⟨v3, hRightRun⟩ := hRight
    -- Check Vert flag (m - 1 - i > 0 ↔ i + 1 < m)
    have hVert : ∃ v4, RunLe prog (B + 1)
        ⟨some .tileCheckVert, v3,
          st bits.tail n (m - 1 - i) rem tb up kv (bitEncode (e2 ++ acc)) []⟩
        ⟨some .tileStep, v4,
          st bits.tail n (m - 1 - i) rem tb up kv
            (bitEncode (tileBlockEdges m n i c isOr ++ acc)) []⟩ := by
      by_cases him : i + 1 < m
      · obtain ⟨mr, hmr⟩ : ∃ mr, m - 1 - i = mr + 1 := ⟨m - 2 - i, by omega⟩
        have hpeek : Run prog 1
            ⟨some .tileCheckVert, v3,
              st bits.tail n (m - 1 - i) rem tb up kv (bitEncode (e2 ++ acc)) []⟩
            ⟨some (.emit .tileVert .copyA), true,
              st bits.tail n (m - 1 - i) rem tb up kv (bitEncode (e2 ++ acc)) []⟩ := by
          refine Run.single ?_
          simp [prog, TM2.stepAux, st, hmr, cnt_succ]
        obtain ⟨v4, hrv⟩ := run_site .tileVert bits.tail n (m - 1 - i) rem tb up kv
          (bitEncode (e2 ++ acc)) [] true
        simp only [siteUseOther, siteOffsets, siteNext, ↓reduceIte] at hrv
        rw [← bitEncode_cons_edge] at hrv
        have hblk : (tb + tOutV, up + tInV) :: (e2 ++ acc) =
            tileBlockEdges m n i c isOr ++ acc := by
          unfold tileBlockEdges
          dsimp only
          simp only [him, ↓reduceIte]
          rfl
        rw [hblk] at hrv
        refine ⟨v4, ((hpeek.le le_rfl).trans hrv).mono ?_⟩
        dsimp only [B, tOutV, tInV, tileV] at htb_le hup_le ⊢; omega
      · have hm0 : m - 1 - i = 0 := by omega
        have hblk : e2 ++ acc = tileBlockEdges m n i c isOr ++ acc := by
          unfold tileBlockEdges
          dsimp only
          simp only [him, ↓reduceIte]
          rfl
        rw [← hblk]
        refine ⟨false, (Run.single ?_).le (by omega)⟩
        simp [prog, TM2.stepAux, st, hm0]
    obtain ⟨v4, hVertRun⟩ := hVert
    -- tileStep
    have hstep : Run prog 1
        ⟨some .tileStep, v4,
          st bits.tail n (m - 1 - i) rem tb up kv
            (bitEncode (tileBlockEdges m n i c isOr ++ acc)) []⟩
        ⟨some .tileHead, v4,
          st bits.tail n (m - 1 - i) rem (tileBase n i (c + 1)) (tileBase n (i + 1) (c + 1))
            (n * varK + (i * (2 * n) + (c + 1)) * tileK)
            (bitEncode (tileBlockEdges m n i c isOr ++ acc)) []⟩ := by
      refine Run.single ?_
      simp only [prog, TM2.stepAux, stepAux_pushList]
      congr 1; funext k
      cases k <;> simp only [st, update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
        List.reverse_replicate, cnt_add]
      · congr 1; dsimp only [tb, tileBase]; ring
      · congr 1; dsimp only [up, tileBase]; ring
      · congr 1; dsimp only [kv]; ring
    obtain ⟨v5, hrec⟩ := ih (c + 1) (by omega) bits.tail (tileBlockEdges m n i c isOr ++ acc) v4
    refine ⟨v5, ((((((hdec.le le_rfl).trans hlist).trans hOrRun).trans hRightRun).trans
      hVertRun).trans (hstep.le le_rfl)).trans hrec |>.mono ?_⟩
    have htl : tileBaseEdges.length = 101 := by decide
    have h1 : 720 * (2 * tb + 2 * tileV) + 630 ≤ B := by dsimp only [B]; omega
    rw [htl]
    nlinarith

private theorem run_gridLoop (m n : ℕ) :
    ∀ (rem i : ℕ), i + rem = m → ∀ (bits : List Bool) (acc : List (ℕ × ℕ)) (v : Bool),
    let B := 720 * (2 * totalVerts (m + 1) n + 4 * tileV) + 630
    ∃ v', RunLe prog (rem * (2 * n * (106 * B + 5) + 2 * n + 4) + 1)
      ⟨some .rowHead, v,
        st bits n rem 0 (tileBase n i 0) (tileBase n (i + 1) 0)
          (n * varK + (i * (2 * n)) * tileK) (bitEncode acc) []⟩
      ⟨some (.serK (.emit .hv)), v',
        st (bits.drop (rem * (2 * n))) n 0 0 (totalVerts m n) (totalVerts (m + 1) n)
          (totalK m n) (bitEncode (gridLoopEdges m n i rem bits acc)) []⟩ := by
  intro rem
  induction rem with
  | zero =>
    intro i _hi bits acc v
    have him : i = m := by omega
    rw [him]
    have hd := decr_run_zero (M := prog) (self := .rowHead) (ifZero := .serK (.emit .hv))
      (ifPos := .loadCols) (k := K.mCnt) rfl v
      (S := st bits n 0 0 (tileBase n m 0) (tileBase n (m + 1) 0)
        (n * varK + (m * (2 * n)) * tileK) (bitEncode acc) []) rfl
    have hcfg : (⟨some (.serK (.emit .hv)), Flag.tag false,
          st bits n 0 0 (tileBase n m 0) (tileBase n (m + 1) 0)
            (n * varK + (m * (2 * n)) * tileK) (bitEncode acc) []⟩ : TM2.Cfg Γ Lab Bool) =
        ⟨some (.serK (.emit .hv)), false,
          st (bits.drop (0 * (2 * n))) n 0 0 (totalVerts m n) (totalVerts (m + 1) n)
            (totalK m n) (bitEncode (gridLoopEdges m n m 0 bits acc)) []⟩ := by
      simp [gridLoopEdges, tileBase, totalVerts, totalK, Flag.tag]
    exact ⟨false, (hcfg ▸ hd).le (by omega)⟩
  | succ rem ih =>
    intro i hi bits acc v
    set B := 720 * (2 * totalVerts (m + 1) n + 4 * tileV) + 630
    have hsub : m - 1 - i = rem := by omega
    have hdec : Run prog 1
        ⟨some .rowHead, v,
          st bits n (rem + 1) 0 (tileBase n i 0) (tileBase n (i + 1) 0)
            (n * varK + (i * (2 * n)) * tileK) (bitEncode acc) []⟩
        ⟨some .loadCols, true,
          st bits n rem 0 (tileBase n i 0) (tileBase n (i + 1) 0)
            (n * varK + (i * (2 * n)) * tileK) (bitEncode acc) []⟩ := by
      have hd := decr_run_cnt (M := prog) (self := .rowHead) (ifZero := .serK (.emit .hv))
        (ifPos := .loadCols) (k := K.mCnt) (u := U) rfl v
        (S := st bits n (rem + 1) 0 (tileBase n i 0) (tileBase n (i + 1) 0)
          (n * varK + (i * (2 * n)) * tileK) (bitEncode acc) []) rfl
      have hcfg : update (st bits n (rem + 1) 0 (tileBase n i 0) (tileBase n (i + 1) 0)
          (n * varK + (i * (2 * n)) * tileK) (bitEncode acc) []) K.mCnt (cnt U rem) =
          st bits n rem 0 (tileBase n i 0) (tileBase n (i + 1) 0)
            (n * varK + (i * (2 * n)) * tileK) (bitEncode acc) [] := by
        funext k; cases k <;> simp [st]
      exact hcfg ▸ hd
    have hload := run_loadCols bits rem (tileBase n i 0) (tileBase n (i + 1) 0)
      (n * varK + (i * (2 * n)) * tileK) (bitEncode acc) n 0 0 true
    have hload_s : update (st bits n rem 0 (tileBase n i 0) (tileBase n (i + 1) 0)
        (n * varK + (i * (2 * n)) * tileK) (bitEncode acc) []) K.tmp (cnt U 0) =
        st bits n rem 0 (tileBase n i 0) (tileBase n (i + 1) 0)
          (n * varK + (i * (2 * n)) * tileK) (bitEncode acc) [] := by
      funext k; cases k <;> simp [st]
    rw [hload_s, Nat.zero_add, Nat.zero_add] at hload
    have hrest : Run prog (n + 1)
        ⟨some .restNRow, false,
          update (st bits 0 rem (2 * n) (tileBase n i 0) (tileBase n (i + 1) 0)
            (n * varK + (i * (2 * n)) * tileK) (bitEncode acc) []) K.tmp (cnt U n)⟩
        ⟨some .tileHead, false,
          st bits n rem (2 * n) (tileBase n i 0) (tileBase n (i + 1) 0)
            (n * varK + (i * (2 * n)) * tileK) (bitEncode acc) []⟩ := by
      have hx := xfer_run (M := prog) (self := .restNRow) (next := .tileHead) (k := K.tmp)
        (ps := [⟨K.nCnt, U⟩]) rfl (by simp [List.NodupKeys]) (by decide) U n false
        (update (st bits 0 rem (2 * n) (tileBase n i 0) (tileBase n (i + 1) 0)
          (n * varK + (i * (2 * n)) * tileK) (bitEncode acc) []) K.tmp (cnt U n)) (by simp)
      have hcfg : addU [⟨K.nCnt, U⟩] n
          (update (update (st bits 0 rem (2 * n) (tileBase n i 0) (tileBase n (i + 1) 0)
            (n * varK + (i * (2 * n)) * tileK) (bitEncode acc) []) K.tmp (cnt U n)) K.tmp []) =
          st bits n rem (2 * n) (tileBase n i 0) (tileBase n (i + 1) 0)
            (n * varK + (i * (2 * n)) * tileK) (bitEncode acc) [] := by
        funext k; cases k <;> simp [st, addU]
      exact hcfg ▸ hx
    obtain ⟨v1, hrow⟩ := run_rowLoop m n i (by omega) (2 * n) 0 (by omega) bits acc false
    rw [hsub, Nat.add_zero] at hrow
    set r := rowLoopEdges m n i 0 (2 * n) bits acc
    obtain ⟨v2, hrec⟩ := ih (i + 1) (by omega) r.2 r.1 v1
    have hdrop : r.2.drop (rem * (2 * n)) = bits.drop ((rem + 1) * (2 * n)) := by
      have hr2 : r.2 = bits.drop (2 * n) := by
        clear hrow hrec
        have : ∀ c k b a, (rowLoopEdges m n i c k b a).2 = b.drop k := by
          intro c k
          induction k generalizing c with
          | zero => intro b a; simp [rowLoopEdges]
          | succ k ihk =>
            intro b a; rw [rowLoopEdges, ihk]
            cases b <;> simp
        exact this 0 (2 * n) bits acc
      rw [hr2, List.drop_drop, show 2 * n + rem * (2 * n) = (rem + 1) * (2 * n) by ring]
    rw [hdrop] at hrec
    refine ⟨v2, (((((hdec.trans hload).trans hrest).le le_rfl).trans hrow).trans hrec).mono ?_⟩
    dsimp only [B]
    nlinarith

/-! #### 4. Serialization (`serK` -> `frameE` -> `unrevE` -> `serN` -> `done`) -/

private theorem run_serialize (x : List Bool) (n m other : ℕ) (es : List (ℕ × ℕ)) (v : Bool) :
    let ebits := bitEncode es
    ∃ v' S', RunLe prog (710 * (totalK m n + totalVerts m n) + 3 * ebits.length + 620)
      ⟨some (.serK (.emit .hv)), v,
        st x n 0 0 (totalVerts m n) other (totalK m n) ebits []⟩
      ⟨some .done, v', S'⟩ ∧
      S' (.num .O) = bitEncode ((totalVerts m n, es, totalK m n) : DominatingSetInstance) := by
  intro ebits
  set S0 := st x n 0 0 (totalVerts m n) other (totalK m n) ebits []
  -- Step 1: serK (raw encodeNat K onto num.O)
  let locK : ∀ k, List (EmitSS.Γ k) :=
    fun k => (S0 ((numEmb false).e k)).map ((numEmb false).ι k).symm
  have hagK : Agree (numEmb false) locK S0 := by
    intro k; simp [locK, List.map_map, Function.comp_def]
  obtain ⟨v1, UK, rK, hUKo, -, hUKh, hUKt, hUKx, -⟩ :=
    UnaryNat.run_raw (totalK m n) [] v locK
      (by change List.map id (S0 .kCnt) = _; rw [List.map_id]; rfl)
      (by simp [locK, numEmb, numSlot, S0, st])
      (by simp [locK, numEmb, numSlot, S0, st]) (by simp [locK, numEmb, numSlot, S0, st])
      (by simp [locK, numEmb, numSlot, S0, st])
  obtain ⟨S1, rK', hS1a, hS1f⟩ := runLe_embed (numRedirect false) (embeds_num false) rK hagK
  have hS1_eout : S1 (.edge .output) = ebits :=
    (hS1f _ (fun k h => by cases k <;> simp [numEmb, numSlot] at h)).trans rfl
  have hS1_fbuf : S1 .fbuf = [] :=
    (hS1f _ (fun k h => by cases k <;> simp [numEmb, numSlot] at h)).trans rfl
  have hS1_cur : S1 .cur = cnt U (totalVerts m n) :=
    (hS1f _ (fun k h => by cases k <;> simp [numEmb, numSlot] at h)).trans rfl
  have hS1_O : S1 (.num .O) = encodeNat (totalK m n) := by
    simpa [numEmb, numSlot, hUKo] using (hS1a .O).trans (List.map_id' _)
  have hS1_H : S1 (.num .H) = [] := by
    have := hS1a .H; simpa [numEmb, numSlot, hUKh] using this
  have hS1_T : S1 (.num .T) = [] := by
    have := hS1a .T; simpa [numEmb, numSlot, hUKt] using this
  -- Step 2: frameE + unrevE
  obtain ⟨S2, rFr, -, hS2b, hS2f⟩ := emitFrame_run (M := prog) (self := .frameE) (next := .unrevE)
    (a := K.edge .output) (b := K.fbuf) (d := some) (g := id) rfl (by decide) id (fun _ => rfl)
    ebits [] v1 S1 rfl (by simpa using hS1_eout)
  have hS2b' : S2 .fbuf = (delimit ebits).reverse := by simpa [hS1_fbuf] using hS2b
  obtain ⟨v3, S3, rUn, -, hS3O, hS3f⟩ := moveB_run (M := prog) (self := .unrevE)
    (next := .serN (.emit .hv)) (a := K.fbuf) (b := K.num .O) (d := some) (g := id) rfl
    (by decide) (delimit ebits).reverse (delimit ebits).reverse [] false S2 (by simpa using hS2b')
    rfl rfl
  have hS3_O : S3 (.num .O) = delimit ebits ++ encodeNat (totalK m n) := by
    rw [hS3O, hS2f (.num .O) (by decide) (by decide), hS1_O]; simp
  have hS3_cur : S3 .cur = cnt U (totalVerts m n) := by
    rw [hS3f .cur (by decide) (by decide), hS2f .cur (by decide) (by decide), hS1_cur]
  have hS3_H : S3 (.num .H) = [] := by
    rw [hS3f (.num .H) (by decide) (by decide), hS2f (.num .H) (by decide) (by decide), hS1_H]
  have hS3_T : S3 (.num .T) = [] := by
    rw [hS3f (.num .T) (by decide) (by decide), hS2f (.num .T) (by decide) (by decide), hS1_T]
  -- Step 3: serN (framed encodeNat N onto num.O)
  let locN : ∀ k, List (EmitSS.Γ k) :=
    fun k => (S3 ((numEmb true).e k)).map ((numEmb true).ι k).symm
  have hagN : Agree (numEmb true) locN S3 := by
    intro k; simp [locN, List.map_map, Function.comp_def]
  obtain ⟨UN, rN, hUNo, -, -, -, -⟩ :=
    UnaryNat.run_framed (totalVerts m n) (delimit ebits ++ encodeNat (totalK m n)) v3 locN
      (by change List.map id (S3 .cur) = _; rw [List.map_id, hS3_cur])
      (by simp [locN, numEmb, numSlot, hS3_H])
      (by simp [locN, numEmb, numSlot, hS3_T])
      (by change List.map id (S3 (.num .O)) = _; rw [List.map_id, hS3_O])
  obtain ⟨S4, rN', hS4a, -⟩ := runLe_embed (numRedirect true) (embeds_num true) rN hagN
  refine ⟨false, S4, (((rK'.trans (rFr.le le_rfl)).trans (rUn.le le_rfl)).trans rN').mono ?_, ?_⟩
  · rw [List.length_reverse, length_delimit]; omega
  · have h4O : S4 (.num .O) = UN .O := (hS4a .O).trans (List.map_id' _)
    rw [h4O, hUNo, bitEncode_instance_eq, List.append_assoc]

/-! #### 5. Header parsing (`parseN`, `parseM`, `badOut`) -/

private theorem run_parseN (x : List Bool) : ∀ (n : ℕ) (v : Bool),
    match parseUnary x with
    | some (k, r) =>
      if n + k = 0 then
        Run prog (k + 1) ⟨some .parseN, v, st x n 0 0 0 0 0 [] []⟩
          ⟨some .badOut, false, st r 0 0 0 0 0 0 [] []⟩
      else
        Run prog (k + 1) ⟨some .parseN, v, st x n 0 0 0 0 0 [] []⟩
          ⟨some .parseM, true, st r (n + k) 0 0 0 0 0 [] []⟩
    | none =>
      ∃ v', Run prog (x.length + 1) ⟨some .parseN, v, st x n 0 0 0 0 0 [] []⟩
        ⟨some .badOut, v', st [] (n + x.length) 0 0 0 0 0 [] []⟩ := by
  induction x with
  | nil =>
    intro n v
    refine ⟨false, Run.single ?_⟩
    simp [prog, TM2.stepAux, st]
  | cons b x ih =>
    intro n v
    cases b with
    | false =>
      simp only [parseUnary, Nat.add_zero]
      cases n with
      | zero =>
        simp only [↓reduceIte]
        refine Run.single ?_
        simp only [prog, TM2.stepAux, st, List.head?_cons, Option.isSome_some, id_eq,
          Bool.cond_true, Option.getD_some, Bool.cond_false, List.tail_cons,
          update_of_ne (by decide : K.nCnt ≠ K.X), cnt_zero, List.head?_nil, Option.isSome_none]
        congr 1; funext k; cases k <;> rfl
      | succ n =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        refine Run.single ?_
        simp only [prog, TM2.stepAux, st, List.head?_cons, Option.isSome_some, id_eq,
          Bool.cond_true, Option.getD_some, Bool.cond_false, List.tail_cons,
          update_of_ne (by decide : K.nCnt ≠ K.X), cnt_succ]
        congr 1; funext k; cases k <;> rfl
    | true =>
      have h1 : Run prog 1 ⟨some .parseN, v, st (true :: x) n 0 0 0 0 0 [] []⟩
          ⟨some .parseN, true, st x (n + 1) 0 0 0 0 0 [] []⟩ := by
        refine Run.single ?_
        simp only [prog, TM2.stepAux, st, List.head?_cons, Option.isSome_some, id_eq,
          Bool.cond_true, Option.getD_some, List.tail_cons]
        congr 1; funext k; cases k <;> simp [st, cnt_succ]
      have hih := ih (n + 1) true
      simp only [parseUnary]
      cases hp : parseUnary x with
      | none =>
        simp only [hp] at hih
        obtain ⟨v', hr⟩ := hih
        have hcfg : (⟨some .badOut, v', st [] (n + 1 + x.length) 0 0 0 0 0 [] []⟩ :
            TM2.Cfg Γ Lab Bool) =
            ⟨some .badOut, v', st [] (n + (true :: x).length) 0 0 0 0 0 [] []⟩ := by
          rw [show n + 1 + x.length = n + (true :: x).length by simp; omega]
        exact ⟨v', hcfg ▸ (h1.trans hr).of_eq (by simp; omega)⟩
      | some p =>
        obtain ⟨k, r⟩ := p
        simp only [hp, Option.map_some, show n + 1 + k ≠ 0 by omega, ↓reduceIte] at hih ⊢
        have hcfg : (⟨some .parseM, true, st r (n + 1 + k) 0 0 0 0 0 [] []⟩ :
            TM2.Cfg Γ Lab Bool) =
            ⟨some .parseM, true, st r (n + (k + 1)) 0 0 0 0 0 [] []⟩ := by
          rw [show n + 1 + k = n + (k + 1) by omega]
        exact hcfg ▸ (h1.trans hih).of_eq (by omega)

private theorem run_parseM (x : List Bool) (n : ℕ) : ∀ (m : ℕ) (v : Bool),
    match parseUnary x with
    | some (k, r) =>
      if m + k = 0 then
        Run prog (k + 1) ⟨some .parseM, v, st x n m 0 0 0 0 [] []⟩
          ⟨some .badOut, false, st r n 0 0 0 0 0 [] []⟩
      else
        Run prog (k + 1) ⟨some .parseM, v, st x n m 0 0 0 0 [] []⟩
          ⟨some .initVar, true, st r n (m + k) 0 0 0 0 [] []⟩
    | none =>
      ∃ v', Run prog (x.length + 1) ⟨some .parseM, v, st x n m 0 0 0 0 [] []⟩
        ⟨some .badOut, v', st [] n (m + x.length) 0 0 0 0 [] []⟩ := by
  induction x with
  | nil =>
    intro m v
    refine ⟨false, Run.single ?_⟩
    simp [prog, TM2.stepAux, st]
  | cons b x ih =>
    intro m v
    cases b with
    | false =>
      simp only [parseUnary, Nat.add_zero]
      cases m with
      | zero =>
        simp only [↓reduceIte]
        refine Run.single ?_
        simp only [prog, TM2.stepAux, st, List.head?_cons, Option.isSome_some, id_eq,
          Bool.cond_true, Option.getD_some, Bool.cond_false, List.tail_cons,
          update_of_ne (by decide : K.mCnt ≠ K.X), cnt_zero, List.head?_nil, Option.isSome_none]
        congr 1; funext k; cases k <;> rfl
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        refine Run.single ?_
        simp only [prog, TM2.stepAux, st, List.head?_cons, Option.isSome_some, id_eq,
          Bool.cond_true, Option.getD_some, Bool.cond_false, List.tail_cons,
          update_of_ne (by decide : K.mCnt ≠ K.X), cnt_succ]
        congr 1; funext k; cases k <;> rfl
    | true =>
      have h1 : Run prog 1 ⟨some .parseM, v, st (true :: x) n m 0 0 0 0 [] []⟩
          ⟨some .parseM, true, st x n (m + 1) 0 0 0 0 [] []⟩ := by
        refine Run.single ?_
        simp only [prog, TM2.stepAux, st, List.head?_cons, Option.isSome_some, id_eq,
          Bool.cond_true, Option.getD_some, List.tail_cons]
        congr 1; funext k; cases k <;> simp [st, cnt_succ]
      have hih := ih (m + 1) true
      simp only [parseUnary]
      cases hp : parseUnary x with
      | none =>
        simp only [hp] at hih
        obtain ⟨v', hr⟩ := hih
        have hcfg : (⟨some .badOut, v', st [] n (m + 1 + x.length) 0 0 0 0 [] []⟩ :
            TM2.Cfg Γ Lab Bool) =
            ⟨some .badOut, v', st [] n (m + (true :: x).length) 0 0 0 0 [] []⟩ := by
          rw [show m + 1 + x.length = m + (true :: x).length by simp; omega]
        exact ⟨v', hcfg ▸ (h1.trans hr).of_eq (by simp; omega)⟩
      | some p =>
        obtain ⟨k, r⟩ := p
        simp only [hp, Option.map_some, show m + 1 + k ≠ 0 by omega, ↓reduceIte] at hih ⊢
        have hcfg : (⟨some .initVar, true, st r n (m + 1 + k) 0 0 0 0 [] []⟩ :
            TM2.Cfg Γ Lab Bool) =
            ⟨some .initVar, true, st r n (m + (k + 1)) 0 0 0 0 [] []⟩ := by
          rw [show m + 1 + k = m + (k + 1) by omega]
        exact hcfg ▸ (h1.trans hih).of_eq (by omega)

/-! #### 6. Edge-list length and bit-length bounds -/

private theorem gridEdges_length_le (m n : ℕ) (bits : List Bool) :
    (gridEdges m n bits).length ≤ 49 * n + m * (2 * n) * 105 := by
  have hvar : ∀ k acc, (varLoopEdges n k acc).length ≤ k * 49 + acc.length := by
    intro k
    induction k with
    | zero => intro acc; simp [varLoopEdges]
    | succ k ih =>
      intro acc
      have hlen : (varBlockEdges n k).length = 49 := by
        simp only [varBlockEdges, shiftEdges, List.length_cons, List.length_reverse,
          List.length_map]
        decide
      rw [varLoopEdges, List.length_append, hlen]
      have := ih acc
      nlinarith
  have htile : ∀ i c isOr, (tileBlockEdges m n i c isOr).length ≤ 105 := by
    intro i c isOr
    have hbl : tileBaseEdges.length = 101 := by decide
    unfold tileBlockEdges
    dsimp only
    split_ifs <;> simp [shiftEdges, hbl]
  have hrow : ∀ i c rem b acc,
      (rowLoopEdges m n i c rem b acc).1.length ≤ rem * 105 + acc.length := by
    intro i c rem
    induction rem generalizing c with
    | zero => intro b acc; simp [rowLoopEdges]
    | succ rem ih =>
      intro b acc
      rw [rowLoopEdges]
      have h1 := ih (c + 1) b.tail (tileBlockEdges m n i c (b.headD false) ++ acc)
      have h2 := htile i c (b.headD false)
      rw [List.length_append] at h1
      nlinarith
  have hgrid : ∀ i rem b acc,
      (gridLoopEdges m n i rem b acc).length ≤ rem * (2 * n) * 105 + acc.length := by
    intro i rem
    induction rem generalizing i with
    | zero => intro b acc; simp [gridLoopEdges]
    | succ rem ih =>
      intro b acc
      rw [gridLoopEdges]
      have h1 := ih (i + 1) (rowLoopEdges m n i 0 (2 * n) b acc).2
        (rowLoopEdges m n i 0 (2 * n) b acc).1
      have h2 := hrow i 0 (2 * n) b acc
      nlinarith
  have h1 := hgrid 0 m bits (varLoopEdges n n [])
  have h2 := hvar n []
  simp only [List.length_nil, Nat.add_zero] at h2
  rw [gridEdges]
  nlinarith

private theorem bitEncode_edges_length_le (N : ℕ) (es : List (ℕ × ℕ))
    (h : ∀ e ∈ es, e.1 ≤ N ∧ e.2 ≤ N) :
    (bitEncode es).length ≤ es.length * (6 * N + 3) := by
  induction es with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    have he := h e (List.mem_cons_self ..)
    have he1 : (encodeNat e.1).length ≤ N := (EmitSS.encodeNat_length_le e.1).trans he.1
    have he2 : (encodeNat e.2).length ≤ N := (EmitSS.encodeNat_length_le e.2).trans he.2
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    change (delimit (delimit (encodeNat e.1) ++ encodeNat e.2) ++ bitEncode es).length ≤ _
    rw [List.length_append, length_delimit, List.length_append, length_delimit, List.length_cons]
    nlinarith

/-! #### 7. Packaging as a `Host.Comp` and proving `IsPolyTime emitGrid` -/

/- Full list of stacks of the Stage-2 machine, without duplicates. -/
def allKs : List K :=
  [.X, .nCnt, .mCnt, .cols, .cur, .other, .kCnt, .tmp, .fbuf,
   .edge .second, .edge .buffer, .edge .output,
   .edge (.local .X), .edge (.local .O), .edge (.local .A), .edge (.local .H),
   .edge (.local .N), .edge (.local .M), .edge (.local .C), .edge (.local .S1),
   .edge (.local .S2), .edge (.local .Y), .edge (.local .Z), .edge (.local .T),
   .edge (.local .L), .edge (.local .R), .edge (.local .Rt),
   .num .X, .num .O, .num .A, .num .H, .num .N, .num .M, .num .C, .num .S1,
   .num .S2, .num .Y, .num .Z, .num .T, .num .L, .num .R, .num .Rt]

/- The Stage-2 grid-emitting machine as a `Host.Comp`. -/
abbrev comp : Host.Comp where
  K := K
  Γ := Γ
  L := Lab
  prog := prog
  ks := allKs
  ks_nodup := by decide
  mem_ks k := by
    cases k with
    | edge ek =>
      cases ek with
      | «local» lk => cases lk <;> decide
      | _ => decide
    | num nk => cases nk <;> decide
    | _ => decide

/- `emitGrid` is computable in polynomial time. -/
theorem isPolyTime_emitGrid : IsPolyTime emitGrid := by
  refine Host.isPolyTime_reduction (c := comp) (cX := K.X) (cO := K.num .O) (gX := id)
    (start := Lab.parseN) (done := Lab.done) (Equiv.refl Bool) emitGrid
    (Polynomial.C 400000000 * (Polynomial.X + 1) ^ 4) rfl fun x => ?_
  have hinit : update (fun k : K => ([] : List (Γ k))) K.X (x.map id) =
      st x 0 0 0 0 0 0 [] [] := by
    funext k
    cases k with
    | edge ek => cases ek <;> rfl
    | num nk => cases nk <;> rfl
    | _ => simp [st]
  rw [hinit]
  have hbad : ∀ (S : ∀ k, List (Γ k)) (v : Bool), S (.num .O) = [] →
      ∃ v' S', Run prog 1 ⟨some .badOut, v, S⟩ ⟨some .done, v', S'⟩ ∧
        S' (.num .O) = bitEncode trivialYesInstance := by
    intro S v hO
    refine ⟨v, _, emitR_run (M := prog) (self := .badOut) (next := .done)
      (k := K.num .O) (ys := bitEncode trivialYesInstance) rfl v S, ?_⟩
    simp [hO]
  have hpn := run_parseN x 0 false
  cases hp1 : parseUnary x with
  | none =>
    simp only [hp1] at hpn
    obtain ⟨v1, hr1⟩ := hpn
    obtain ⟨v2, S2, hr2, hO⟩ := hbad (st [] (0 + x.length) 0 0 0 0 0 [] []) v1 rfl
    refine ⟨v2, S2, (hr1.trans hr2).le ?_, ?_⟩
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      have : x.length + 1 ≤ (x.length + 1) ^ 4 := Nat.le_self_pow (by decide) _
      nlinarith
    · simp [emitGrid, parseHeader, hp1, hO]
  | some p1 =>
    obtain ⟨n, r1⟩ := p1
    have hlen1 := parseUnary_length hp1
    simp only [hp1, Nat.zero_add] at hpn
    by_cases hn0 : n = 0
    · simp only [hn0, ↓reduceIte] at hpn
      obtain ⟨v2, S2, hr2, hO⟩ := hbad (st r1 0 0 0 0 0 0 [] []) false rfl
      refine ⟨v2, S2, (hpn.trans hr2).le ?_, ?_⟩
      · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        have : 1 ≤ (x.length + 1) ^ 4 := Nat.one_le_pow 4 _ (by omega)
        nlinarith
      · simp [emitGrid, parseHeader, hp1, hn0, hO]
    · simp only [hn0, ↓reduceIte] at hpn
      have hpm := run_parseM r1 n 0 true
      cases hp2 : parseUnary r1 with
      | none =>
        simp only [hp2] at hpm
        obtain ⟨v2, hr2⟩ := hpm
        obtain ⟨v3, S3, hr3, hO⟩ := hbad (st [] n (0 + r1.length) 0 0 0 0 [] []) v2 rfl
        refine ⟨v3, S3, ((hpn.trans hr2).trans hr3).le ?_, ?_⟩
        · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
          have : x.length + 1 ≤ (x.length + 1) ^ 4 := Nat.le_self_pow (by decide) _
          nlinarith
        · simp [emitGrid, parseHeader, hp1, hn0, hp2, hO]
      | some p2 =>
        obtain ⟨m, bits⟩ := p2
        have hlen2 := parseUnary_length hp2
        simp only [hp2, Nat.zero_add] at hpm
        by_cases hm0 : m = 0
        · simp only [hm0, ↓reduceIte] at hpm
          obtain ⟨v3, S3, hr3, hO⟩ := hbad (st bits n 0 0 0 0 0 [] []) false rfl
          refine ⟨v3, S3, ((hpn.trans hpm).trans hr3).le ?_, ?_⟩
          · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
              Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
            have : x.length + 1 ≤ (x.length + 1) ^ 4 := Nat.le_self_pow (by decide) _
            nlinarith
          · simp [emitGrid, parseHeader, hp1, hn0, hp2, hm0, hO]
        · simp only [hm0, ↓reduceIte] at hpm
          have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
          have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
          -- initVar + restNInit
          have hinitV := run_initVar bits m n 0 0 0 true
          have hinitV_s : update (st bits n m 0 0 0 0 [] []) K.tmp (cnt U 0) =
              st bits n m 0 0 0 0 [] [] := by funext k; cases k <;> simp [st]
          rw [hinitV_s, Nat.zero_add, Nat.zero_add] at hinitV
          have hrestV : Run prog (n + 1)
              ⟨some .restNInit, false,
                update (st bits 0 m n 0 (n * varV) 0 [] []) K.tmp (cnt U n)⟩
              ⟨some .varHead, false,
                st bits n m n (varBase 0) (n * varV + 2 * 0 * tileV) (0 * varK)
                  (bitEncode ([] : List (ℕ × ℕ))) []⟩ := by
            have hx := xfer_run (M := prog) (self := .restNInit) (next := .varHead) (k := K.tmp)
              (ps := [⟨K.nCnt, U⟩]) rfl (by simp [List.NodupKeys]) (by decide) U n false
              (update (st bits 0 m n 0 (n * varV) 0 [] []) K.tmp (cnt U n)) (by simp)
            have hcfg : addU [⟨K.nCnt, U⟩] n
                (update (update (st bits 0 m n 0 (n * varV) 0 [] []) K.tmp (cnt U n)) K.tmp []) =
                st bits n m n (varBase 0) (n * varV + 2 * 0 * tileV) (0 * varK)
                  (bitEncode ([] : List (ℕ × ℕ))) [] := by
              funext k; cases k <;> simp [st, addU, varBase]
              rfl
            exact hcfg ▸ hx
          -- varLoop
          obtain ⟨vV, hvarL⟩ := run_varLoop bits n m n 0 (Nat.zero_add n) [] false
          rw [foldl_range'_varLoopEdges] at hvarL
          -- gridLoop
          obtain ⟨vG, hgridL⟩ :=
            run_gridLoop m n m 0 (Nat.zero_add m) bits (varLoopEdges n n []) vV
          have htile0 : st bits n m 0 (n * varV) (n * varV + 2 * n * tileV) (n * varK)
              (bitEncode (varLoopEdges n n [])) [] =
              st bits n m 0 (tileBase n 0 0) (tileBase n (0 + 1) 0)
                (n * varK + 0 * (2 * n) * tileK) (bitEncode (varLoopEdges n n [])) [] := by
            funext k; cases k <;> simp only [st]
            · congr 1; dsimp only [tileBase]; ring
            · congr 1; dsimp only [tileBase]; ring
            · congr 1; ring
          rw [← htile0] at hgridL
          -- serialize
          obtain ⟨vF, SF, hser, hFO⟩ := run_serialize (bits.drop (m * (2 * n))) n m
            (totalVerts (m + 1) n) (gridEdges m n bits) vG
          have hrun_all := ((((((hpn.trans hpm).trans hinitV).trans hrestV).le le_rfl).trans
            hvarL).trans hgridL).trans hser
          refine ⟨vF, SF, hrun_all.mono ?_, ?_⟩
          · -- Polynomial bound: 400_000_000 * (|x| + 1)^4
            simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
              Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
            set L := x.length + 1
            have hL1 : 1 ≤ L := by omega
            have hnL : n ≤ L := by omega
            have hmL : m ≤ L := by omega
            have hm1L : m + 1 ≤ L := by omega
            have hnm : m * n ≤ L * L := Nat.mul_le_mul hmL hnL
            have hm1n : (m + 1) * n ≤ L * L := Nat.mul_le_mul hm1L hnL
            have hL2 : L ≤ L * L := Nat.le_mul_self L
            have hL3 : L * L ≤ L * L * L := Nat.le_mul_of_pos_right _ hL1
            have hL4 : L * L * L ≤ L ^ 4 := by
              have : L ^ 4 = L * L * L * L := by ring
              rw [this]; exact Nat.le_mul_of_pos_right _ hL1
            have hN_le : totalVerts (m + 1) n ≤ 215 * (L * L) := by
              dsimp only [totalVerts, varV, tileV]
              nlinarith
            have hN0_le : totalVerts m n ≤ 215 * (L * L) := by
              dsimp only [totalVerts, varV, tileV]
              nlinarith
            have hK_le : totalK m n ≤ 72 * (L * L) := by
              dsimp only [totalK, varK, tileK]
              nlinarith
            set BV := 720 * (2 * (n * varV + 2 * n * tileV) + 2 * tileV + 2 * varV) + 630
            set BG := 720 * (2 * totalVerts (m + 1) n + 4 * tileV) + 630
            have hBV_le : BV ≤ 400000 * (L * L) := by
              dsimp only [BV, varV, tileV]; nlinarith
            have hBG_le : BG ≤ 600000 * (L * L) := by
              dsimp only [BG, tileV]; nlinarith
            have hE_len : (gridEdges m n bits).length ≤ 260 * (L * L) := by
              have := gridEdges_length_le m n bits
              nlinarith
            have hE_bits : (bitEncode (gridEdges m n bits)).length ≤ 340000 * (L ^ 4) := by
              have hb := bitEncode_edges_length_le (totalVerts m n) (gridEdges m n bits)
                (fun e he => by
                  obtain ⟨h1, h2⟩ := gridEdges_bounds hm_pos bits he
                  exact ⟨by omega, by omega⟩)
              have hprod : (gridEdges m n bits).length * (6 * totalVerts m n + 3) ≤
                  (260 * (L * L)) * (6 * (215 * (L * L)) + 3) :=
                Nat.mul_le_mul hE_len (by omega)
              have hpow : L * L * (L * L) = L ^ 4 := by ring
              nlinarith
            have hpow : L * L * (L * L) = L ^ 4 := by ring
            have hpow3 : L * (L * L) = L * L * L := by ring
            have hstepV : n * (50 * BV + 2) ≤ L * (50 * (400000 * (L * L)) + 2) :=
              Nat.mul_le_mul hnL (by linarith)
            have hstepG1 : 2 * n * (106 * BG + 5) ≤ 2 * L * (106 * (600000 * (L * L)) + 5) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 2 hnL) (by linarith)
            have hstepG : m * (2 * n * (106 * BG + 5) + 2 * n + 4) ≤
                L * (2 * L * (106 * (600000 * (L * L)) + 5) + 2 * L + 4) :=
              Nat.mul_le_mul hmL (by linarith)
            nlinarith
          · simpa [emitGrid, parseHeader, hp1, hn0, hp2, hm0, gridInstance] using hFO

end MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.EmitGrid
