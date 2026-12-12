/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.GraphColoringDefs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import CSLibExt.Computability.Complexity.Karp.BinaryCspVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Tactic.FinCases
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.BoolClosure

/-!
# CUT COVER belongs to NP

This module defines CUT COVER and proves membership in NP. A feasible well-formed
instance has a cover using at most one cut per listed edge. A bounded exponent transducer
reduces verification to the existing sparse GRAPH COLORING verifier, preserving raw
framing checks and accepting successfully decoded noncanonical natural-number payloads.

Source:
R. Motwani and J. Naor, "On exact and approximate cut covers of graphs", Technical Note
STAN-CS-TN-94-11, Department of Computer Science, Stanford University (1994), Theorem 2.1;
P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000),
MINIMUM CUT COVER (citing Motwani and Naor);
R. Loulou, "Minimal cut cover of a graph with an application to the testing of electronic
boards", Operations Research Letters 12 (1992), 301-305, doi:10.1016/0167-6377(92)90089-L
(introduces the problem).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CutCover

open GraphColoring (GraphColoringInstance Graph WellFormed)

/-- Some collection of at most `K` vertex subsets `V₀, ..., Vₘ₋₁` cuts every edge: for each edge
`uv`, some `Vⱼ` contains exactly one of `u` and `v`. -/
def CutCoverFeasible (i : GraphColoringInstance) : Prop :=
  ∃ m ≤ i.2.2, ∃ V : Fin m → Finset (Fin i.1), ∀ u v, (Graph i).Adj u v →
    ∃ j, (u ∈ V j ∧ v ∉ V j) ∨ (u ∉ V j ∧ v ∈ V j)

open Classical in
/-- CUT COVER as a decision problem over bitstrings. -/
noncomputable def cutCoverDec : MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := GraphColoringInstance) x with
  | some i => decide (WellFormed i ∧ CutCoverFeasible i)
  | none => false

private theorem feasible_iff_colorable (i : GraphColoringInstance) :
    CutCoverFeasible i ↔ (Graph i).Colorable (2 ^ i.2.2) := by
  classical
  constructor
  · rintro ⟨m, hm, V, hV⟩
    let c : (Graph i).Coloring (Fin m → Bool) := SimpleGraph.Coloring.mk
      (fun u j => decide (u ∈ V j)) (by
        intro u v huv he
        obtain ⟨j, hj⟩ := hV u v huv
        have he' := congrFun he j
        rcases hj with hj | hj <;> simp [hj.1, hj.2] at he')
    have hc := c.colorable
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hc
    exact hc.mono (Nat.pow_le_pow_right (by decide) hm)
  · rintro ⟨c⟩
    have hcard : Fintype.card (Fin i.2.2 → Bool) = 2 ^ i.2.2 := by simp
    let e : (Fin i.2.2 → Bool) ≃ Fin (2 ^ i.2.2) :=
      (Fintype.equivFin (Fin i.2.2 → Bool)).trans (finCongr hcard)
    let V : Fin i.2.2 → Finset (Fin i.1) :=
      fun j => Finset.univ.filter fun u => e.symm (c u) j = true
    refine ⟨i.2.2, le_rfl, V, fun u v huv => ?_⟩
    have hne : e.symm (c u) ≠ e.symm (c v) := fun h => c.valid huv (e.symm.injective h)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    refine ⟨j, ?_⟩
    cases hu : e.symm (c u) j <;> cases hv : e.symm (c v) j <;>
      simp_all [V]

private theorem feasible_sparse (i : GraphColoringInstance) (hw : WellFormed i)
    (h : CutCoverFeasible i) :
    ∃ m ≤ i.2.2, m ≤ i.2.1.length ∧
      ∃ V : Fin m → Finset (Fin i.1), ∀ u v, (Graph i).Adj u v →
        ∃ j, (u ∈ V j ∧ v ∉ V j) ∨ (u ∉ V j ∧ v ∈ V j) := by
  classical
  obtain ⟨m, hm, V, hV⟩ := h
  let edges := i.2.1.toFinset
  have sep (e : ↥edges) : ∃ j,
      (⟨e.val.1, (hw.2 e.val (List.mem_toFinset.mp e.property)).1⟩ ∈ V j ∧
        ⟨e.val.2, (hw.2 e.val (List.mem_toFinset.mp e.property)).2.1⟩ ∉ V j) ∨
      (⟨e.val.1, (hw.2 e.val (List.mem_toFinset.mp e.property)).1⟩ ∉ V j ∧
        ⟨e.val.2, (hw.2 e.val (List.mem_toFinset.mp e.property)).2.1⟩ ∈ V j) := by
    apply hV
    change _ ≠ _ ∧ (_ ∈ i.2.1 ∨ _ ∈ i.2.1)
    exact ⟨fun h => (hw.2 e.val (List.mem_toFinset.mp e.property)).2.2.1
      (congrArg Fin.val h), Or.inl (List.mem_toFinset.mp e.property)⟩
  let choose : ↥edges → Fin m := fun e => Classical.choose (sep e)
  let used : Finset (Fin m) := Finset.univ.image choose
  have hused : used.card ≤ edges.card := by
    exact (Finset.card_image_le).trans (by simp)
  let V' : Fin used.card → Finset (Fin i.1) :=
    fun j => V ((used.equivFin.symm j).val)
  refine ⟨used.card, (Finset.card_le_univ used).trans (by simpa using hm),
    hused.trans (List.toFinset_card_le i.2.1), V', fun u v huv => ?_⟩
  change u ≠ v ∧ ((u.val, v.val) ∈ i.2.1 ∨ (v.val, u.val) ∈ i.2.1) at huv
  rcases huv.2 with he | he
  · let e : ↥edges := ⟨(u.val, v.val), List.mem_toFinset.mpr he⟩
    have hc := Classical.choose_spec (sep e)
    have hj : choose e ∈ used := Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩
    refine ⟨used.equivFin ⟨choose e, hj⟩, ?_⟩
    simpa [V', choose, e] using hc
  · let e : ↥edges := ⟨(v.val, u.val), List.mem_toFinset.mpr he⟩
    have hc := Classical.choose_spec (sep e)
    have hj : choose e ∈ used := Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩
    refine ⟨used.equivFin ⟨choose e, hj⟩, ?_⟩
    have hc' : (v ∈ V' (used.equivFin ⟨choose e, hj⟩) ∧
        u ∉ V' (used.equivFin ⟨choose e, hj⟩)) ∨
        (v ∉ V' (used.equivFin ⟨choose e, hj⟩) ∧
          u ∈ V' (used.equivFin ⟨choose e, hj⟩)) := by
      simpa [V', choose, e] using hc
    rcases hc' with hc' | hc'
    · exact Or.inr ⟨hc'.2, hc'.1⟩
    · exact Or.inl ⟨hc'.2, hc'.1⟩

private theorem feasible_clamp (i : GraphColoringInstance) (hw : WellFormed i)
    (t : ℕ) (ht : i.2.1.length ≤ t) :
    CutCoverFeasible i ↔ CutCoverFeasible (i.1, i.2.1, min i.2.2 t) := by
  constructor
  · intro h
    obtain ⟨m, hm, he, V, hV⟩ := feasible_sparse i hw h
    exact ⟨m, le_min hm (he.trans ht), V, hV⟩
  · rintro ⟨m, hm, V, hV⟩
    exact ⟨m, hm.trans (min_le_left _ _), V, hV⟩

namespace Clip

open Turing Function MetaMathlibExt.TM2Program
open MetaMathlibExt.BitstringEncoding Cslib.Complexity.FramedCNF
open Cslib.Complexity.PolynomialEncoding.StreamScan

private def output (x : List Bool) : List Bool :=
  match undelimit x with
  | none => [true]
  | some (p, r) => List.replicate (min (Computability.decodeNat p) r.length) false ++ [true]

private def st (x r n a o : List Bool) : Fin 5 → List Bool
  | 0 => x
  | 1 => r
  | 2 => n
  | 3 => a
  | _ => o

private def prog : Fin 9 → TM2.Stmt (fun _ : Fin 5 => Bool) (Fin 9) Bool
  | 0 => .push 4 (fun _ => true) (.goto fun _ => 1)
  | 1 => Cslib.Complexity.FramedCNF.Block.read 0 1 some id 1 2 8
  | 2 => .peek 1 (fun _ o => decide (o = some false)) <| .branch id
      (.push 1 (fun _ => true) (.goto fun _ => 3)) (.goto fun _ => 3)
  | 3 => moveB 1 2 some id 3 4
  | 4 => .peek 0 (fun _ o => o.isSome) <| .branch id
      (.peek 2 (fun _ o => o.isSome) <| .branch id
        (.pop 0 (fun s _ => s) <| .push 4 (fun _ => false) (.goto fun _ => 5))
        (.goto fun _ => 8)) (.goto fun _ => 8)
  | 5 => .pop 2 (fun _ o => o.getD true) <| .branch id
      (.goto fun _ => 6) (.push 3 (fun _ => true) (.goto fun _ => 5))
  | 6 => .peek 2 (fun _ o => o.isSome) <| .branch id
      (.push 2 (fun _ => false) (.goto fun _ => 7)) (.goto fun _ => 7)
  | 7 => moveB 3 2 some id 7 4
  | _ => .halt

private theorem update_st (x r n a o z : List Bool) (k : Fin 5) :
    update (st x r n a o) k z =
      st (if k = 0 then z else x) (if k = 1 then z else r)
        (if k = 2 then z else n) (if k = 3 then z else a)
        (if k = 4 then z else o) := by
  funext j
  fin_cases k <;> fin_cases j <;> rfl

private theorem restore (x p a o : List Bool) (v : Bool) :
    ∃ v', Run prog (a.length + 1) ⟨some 7, v, st x [] p a o⟩
      ⟨some 4, v', st x [] (a.reverse ++ p) [] o⟩ := by
  obtain ⟨v', S, hr, ha, hn, hk⟩ := moveB_run (M := prog) (self := 7) (next := 4)
    (a := (3 : Fin 5)) (b := 2) (d := some) (g := id) rfl (by decide)
    a a [] v (st x [] p a o) (by simp [st]) rfl rfl
  have he : S = st x [] (a.reverse ++ p) [] o := by
    funext k
    fin_cases k
    · exact hk 0 (by decide) (by decide)
    · exact hk 1 (by decide) (by decide)
    · simpa [st] using hn
    · exact ha
    · exact hk 4 (by decide) (by decide)
  exact ⟨v', he ▸ hr⟩

private theorem decrement (p a x o : List Bool) (v : Bool) :
    ∃ v', RunLe prog (2 * p.length + a.length + 3)
      ⟨some 5, v, st x [] p a o⟩
      ⟨some 4, v', st x [] (a.reverse ++ Cslib.Complexity.Karp.CspVerify.decBits p) [] o⟩ := by
  induction p generalizing a v with
  | nil =>
    have hs : Run prog 1 ⟨some 5, v, st x [] [] a o⟩
        ⟨some 6, true, st x [] [] a o⟩ := by
      apply Run.single
      simp [prog, TM2.stepAux, st, update_st]
    have ht : Run prog 1 ⟨some 6, true, st x [] [] a o⟩
        ⟨some 7, false, st x [] [] a o⟩ := by
      apply Run.single
      simp [prog, TM2.stepAux, st]
    obtain ⟨v', hr⟩ := restore x [] a o false
    exact ⟨v', ((hs.trans ht).trans hr).le (by simp; omega)⟩
  | cons b p ih =>
    cases b with
    | false =>
      obtain ⟨v', hr⟩ := ih (true :: a) false
      have hs : Run prog 1 ⟨some 5, v, st x [] (false :: p) a o⟩
          ⟨some 5, false, st x [] p (true :: a) o⟩ := by
        apply Run.single
        simp [prog, TM2.stepAux, st, update_st]
      refine ⟨v', ?_⟩
      simpa [Cslib.Complexity.Karp.CspVerify.decBits, List.reverse_cons,
        List.append_assoc] using ((hs.le le_rfl).trans hr).mono (by simp; omega)
    | true =>
      let q := if p = [] then [] else false :: p
      have hs : Run prog 1 ⟨some 5, v, st x [] (true :: p) a o⟩
          ⟨some 6, true, st x [] p a o⟩ := by
        apply Run.single
        simp [prog, TM2.stepAux, st, update_st]
      have ht : Run prog 1 ⟨some 6, true, st x [] p a o⟩
          ⟨some 7, p.isEmpty.not, st x [] q a o⟩ := by
        apply Run.single
        cases p <;> simp [prog, TM2.stepAux, st, q, update_st]
      obtain ⟨v', hr⟩ := restore x q a o p.isEmpty.not
      refine ⟨v', ?_⟩
      simpa [q, Cslib.Complexity.Karp.CspVerify.decBits] using
        (((hs.trans ht).trans hr).le (by simp; omega))

private theorem loop (x : List Bool) (n B : ℕ)
    (hb : (Computability.encodeNat n).length ≤ B) (o : List Bool) (v : Bool) :
    ∃ v', RunLe prog (x.length * (2 * B + 5) + 1)
      ⟨some 4, v, st x [] (Computability.encodeNat n) [] o⟩
      ⟨some 8, v', st (x.drop n) [] (Computability.encodeNat (n - x.length)) []
        (List.replicate (min n x.length) false ++ o)⟩ := by
  induction x generalizing n o v with
  | nil =>
    refine ⟨false, (Run.single ?_).le (by simp)⟩
    simp [prog, TM2.stepAux, st]
  | cons b x ih =>
    cases n with
    | zero =>
      refine ⟨false, (Run.single ?_).le (by simp)⟩
      simp [prog, TM2.stepAux, st, Computability.encodeNat, Computability.encodeNum]
    | succ n =>
      have hn : Computability.encodeNat (n + 1) ≠ [] := by
        intro h
        have hz : n + 1 = 0 := by
          have hd0 : Computability.decodeNat [] = 0 := rfl
          simpa only [Computability.decode_encodeNat, hd0] using
            congrArg Computability.decodeNat h
        omega
      have hs : Run prog 1
          ⟨some 4, v, st (b :: x) [] (Computability.encodeNat (n + 1)) [] o⟩
          ⟨some 5, true, st x [] (Computability.encodeNat (n + 1)) [] (false :: o)⟩ := by
        apply Run.single
        cases hp : Computability.encodeNat (n + 1) with
        | nil => exact (hn hp).elim
        | cons c p => simp [prog, TM2.stepAux, st, update_st]
      obtain ⟨v₁, hd⟩ := decrement (Computability.encodeNat (n + 1)) [] x (false :: o) true
      simp only [List.reverse_nil, List.nil_append,
        Cslib.Complexity.Karp.CspVerify.decBits_encodeNat] at hd
      have hb' : (Computability.encodeNat n).length ≤ B := by
        rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
        exact (Nat.size_le_size (Nat.le_succ n)).trans
          (by simpa using hb)
      obtain ⟨v', hr⟩ := ih n hb' (false :: o) v₁
      refine ⟨v', ?_⟩
      have he : List.replicate (min n x.length) false ++ false :: o =
          List.replicate (min (n + 1) (x.length + 1)) false ++ o := by
        rw [min_add_add_right, List.replicate_add]
        simp [List.append_assoc]
      rw [he] at hr
      have ht := ((hs.le le_rfl).trans hd).trans hr
      simpa only [List.drop_succ_cons, List.length_cons, Nat.add_sub_add_right] using
        ht.mono (by simp only [List.length_nil]; nlinarith)

private theorem read_bad (x : List Bool) (hx : undelimit x = none) :
    ∃ v S, RunLe prog (x.length + 1)
      ⟨some 1, false, st x [] [] [] [true]⟩ ⟨some 8, v, S⟩ ∧ S 4 = [true] := by
  let M : Fin 3 → TM2.Stmt (fun _ : Fin 2 => Bool) (Fin 3) Bool
    | 0 => Cslib.Complexity.FramedCNF.Block.read 0 1 some id 0 1 2
    | _ => .halt
  let E : MetaMathlibExt.TM2Embedding.SEmb (fun _ : Fin 2 => Bool)
      (fun _ : Fin 5 => Bool) := {
    e := fun k => k.castLE (by decide)
    inj := by intro a b h; exact Fin.ext (congrArg (fun k : Fin 5 => k.val) h)
    ι := fun _ => Equiv.refl Bool }
  let φ : Fin 3 → Fin 9 | 0 => 1 | 1 => 2 | _ => 8
  have he : MetaMathlibExt.TM2Embedding.Embeds E φ M prog := by
    intro l
    fin_cases l
    · left
      simp [prog, φ, M, E, MetaMathlibExt.TM2Embedding.mapS,
        Cslib.Complexity.FramedCNF.Block.read, isBit, bitOf]; rfl
    · right
      rfl
    · right
      rfl
  let S₀ : Fin 2 → List Bool := fun k => if k = 0 then x else []
  obtain ⟨v, S, hr⟩ := Cslib.Complexity.FramedCNF.Block.run_none (M := M)
    (a := 0) (b := 1) (self := 0) (good := 1) (bad := 2)
    (d := some) (g := id) rfl (by decide) id (fun _ => rfl) x false S₀ (by simp [S₀]) hx
  have ha : MetaMathlibExt.TM2Embedding.Agree E S₀ (st x [] [] [] [true]) := by
    intro k
    fin_cases k <;> simp [E, S₀, st]
  obtain ⟨S', hr', -, hf⟩ := MetaMathlibExt.TM2Embedding.runLe_embed φ he hr ha
  refine ⟨v, S', hr', ?_⟩
  exact hf 4 (by intro k; fin_cases k <;> decide)

private theorem read_good (p r : List Bool) :
    ∃ v S, RunLe prog (10 * ((delimit p ++ r).length + 1) ^ 2)
      ⟨some 1, false, st (delimit p ++ r) [] [] [] [true]⟩
      ⟨some 8, v, S⟩ ∧
      S 4 = List.replicate (min (Computability.decodeNat p) r.length) false ++ [true] := by
  obtain ⟨S, hread, hx, hp, hk⟩ := Cslib.Complexity.FramedCNF.Block.run_delimit
    (M := prog) (a := 0) (b := 1) (self := 1) (good := 2) (bad := 8)
    (d := some) (g := id) rfl (by decide) id (fun _ => rfl) p r false
    (st (delimit p ++ r) [] [] [] [true]) (by simp [st])
  have he : S = st r p.reverse [] [] [true] := by
    funext k
    fin_cases k
    · exact hx
    · simpa [st] using hp
    · exact hk 2 (by decide) (by decide)
    · exact hk 3 (by decide) (by decide)
    · exact hk 4 (by decide) (by decide)
  rw [he] at hread
  have hn : Run prog 1 ⟨some 2, false, st r p.reverse [] [] [true]⟩
      ⟨some 3, decide (p.getLast? = some false),
        st r (normalizeNat p).reverse [] [] [true]⟩ := by
    apply Run.single
    rw [List.getLast?_eq_head?_reverse]
    cases h : p.reverse.head? <;>
      simp only [prog, Fin.isValue, TM2.stepAux, st, h, reduceCtorEq, decide_false,
        Option.some.injEq, Bool.decide_eq_false, id_eq, update_st, one_ne_zero, ↓reduceIte,
        Fin.reduceEq, cond_eq_ite, Bool.false_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        normalizeNat, List.getLast?_eq_head?_reverse]
    rename_i b
    cases b <;> simp [List.reverse_append]
  obtain ⟨v, S', hmove, h1, h2, hkeep⟩ := moveB_run (M := prog)
    (self := 3) (next := 4) (a := (1 : Fin 5)) (b := 2) (d := some) (g := id)
    rfl (by decide) (normalizeNat p).reverse (normalizeNat p).reverse []
    (decide (p.getLast? = some false))
    (st r (normalizeNat p).reverse [] [] [true]) (by simp [st]) rfl rfl
  have hm : S' = st r [] (Computability.encodeNat (Computability.decodeNat p)) [] [true] := by
    funext k
    fin_cases k
    · exact hkeep 0 (by decide) (by decide)
    · exact h1
    · simpa [st, normalizeNat_eq_encode_decode] using h2
    · exact hkeep 3 (by decide) (by decide)
    · exact hkeep 4 (by decide) (by decide)
  rw [hm] at hmove
  have hb : (Computability.encodeNat (Computability.decodeNat p)).length ≤ p.length + 1 := by
    rw [← normalizeNat_eq_encode_decode]
    exact length_normalizeNat_le p
  obtain ⟨v', hloop⟩ := loop r (Computability.decodeNat p) (p.length + 1) hb [true] v
  refine ⟨v', st (r.drop (Computability.decodeNat p)) []
    (Computability.encodeNat (Computability.decodeNat p - r.length)) []
    (List.replicate (min (Computability.decodeNat p) r.length) false ++ [true]), ?_, rfl⟩
  have ht := (((hread.trans hn).trans hmove).le le_rfl).trans hloop
  exact ht.mono (by
    have hl := length_normalizeNat_le p
    simp only [List.length_append, length_delimit, List.length_reverse]
    nlinarith)

private theorem polyOutput : MetaMathlibExt.ComplexityTheory.IsPolyTime output := by
  let c : Cslib.Complexity.Host.Comp := {
    K := Fin 5, Γ := fun _ => Bool, L := Fin 9, prog := prog,
    ks := [0, 1, 2, 3, 4], ks_nodup := by decide, mem_ks := by decide }
  apply Cslib.Complexity.Host.isPolyTime_reduction (c := c)
    (cX := 0) (cO := 4) (gX := id) (start := 0) (done := 8)
    (Equiv.refl Bool) output (Polynomial.C 11 * (Polynomial.X + 1) ^ 2) rfl
  intro x
  have hi : update (fun _ : Fin 5 => ([] : List Bool)) 0 (x.map id) = st x [] [] [] [] := by
    funext k
    fin_cases k <;> simp [st]
  have hs : Run prog 1 ⟨some 0, false, st x [] [] [] []⟩
      ⟨some 1, false, st x [] [] [] [true]⟩ := by
    apply Run.single
    simp [prog, TM2.stepAux, st, update_st]
  rw [hi]
  cases hx : undelimit x with
  | none =>
    obtain ⟨v, S, hr, ho⟩ := read_bad x hx
    refine ⟨v, S, ((hs.le le_rfl).trans hr).mono (by
      simp
      nlinarith [pow_pos (show 0 < x.length + 1 by omega) 2]), ?_⟩
    simpa [c, output, hx] using ho
  | some pr =>
    obtain ⟨p, r⟩ := pr
    have he := (Cslib.CookLevin.undelimit_eq_some_iff x p r).mp hx
    obtain ⟨v, S, hr, ho⟩ := read_good p r
    rw [← he] at hr
    refine ⟨v, S, ((hs.le le_rfl).trans hr).mono (by
      simp
      nlinarith [pow_pos (show 0 < x.length + 1 by omega) 2]), ?_⟩
    simpa [c, output, hx] using ho

end Clip

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory Cslib.Complexity

private def reduce (x : List Bool) : List Bool :=
  (delimit (field true false x) ++ delimit (field true false (field false true x))) ++
    Clip.output (delimit (field false true (field false true x)) ++ x)

private def valid (x : List Bool) : Bool :=
  (undelimit x).isSome && (undelimit (field false true x)).isSome

private theorem polyReduce : IsPolyTime reduce := by
  have hid : IsPolyTime (fun x : List Bool => x) :=
    isPolyTime_dup.comp isPolyTime_fst
  exact polyAppend
    (polyAppend ((polyField true false).comp polyDelimit)
      (((polyField false true).comp (polyField true false)).comp polyDelimit))
    ((polyAppend (((polyField false true).comp (polyField false true)).comp polyDelimit)
      hid).comp Clip.polyOutput)

private theorem polyValid : IsPolyTime valid :=
  IsPolyTime.combine Bool.and polyUndelimitIsSome
    ((polyField false true).comp polyUndelimitIsSome)

private theorem encode_power (n : ℕ) :
    Computability.encodeNat (2 ^ n) = List.replicate n false ++ [true] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ, MetaMathlibExt.TM2Recursive.encodeNat_eq_cons (by positivity)]
    simp [ih, List.replicate_succ]

private theorem decode_pair {α β : Type} [MetaMathlibExt.BitstringEncoding α]
    [MetaMathlibExt.BitstringEncoding β] (x : List Bool) :
    bitDecode (α := α × β) x = (match undelimit x with
      | none => none
      | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
        | some a, some b => some (a, b)
        | _, _ => none) := rfl

private theorem decode_fields (p q r : List Bool) :
    bitDecode (α := GraphColoringInstance) (delimit p ++ delimit q ++ r) =
      (bitDecode (α := List (ℕ × ℕ)) q).map
        (fun es => (Computability.decodeNat p, es, Computability.decodeNat r)) := by
  rw [decode_pair, List.append_assoc, undelimit_delimit]
  dsimp only
  rw [decode_pair, undelimit_delimit]
  dsimp only
  have hp : bitDecode (α := ℕ) p = some (Computability.decodeNat p) := rfl
  have hr : bitDecode (α := ℕ) r = some (Computability.decodeNat r) := rfl
  rw [hp, hr]
  cases bitDecode (α := List (ℕ × ℕ)) q <;> rfl

private theorem reduce_fields (p q r : List Bool) :
    reduce (delimit p ++ delimit q ++ r) =
      delimit p ++ delimit q ++
        Computability.encodeNat (2 ^ min (Computability.decodeNat r)
          (delimit p ++ delimit q ++ r).length) := by
  simp [reduce, field_delimit, List.append_assoc, Clip.output, undelimit_delimit, encode_power]

private theorem reduction_correct (x : List Bool) :
    cutCoverDec x = true ↔ valid x = true ∧ GraphColoring.graphColoringDec (reduce x) = true := by
  classical
  cases hp : undelimit x with
  | none =>
    have hd : bitDecode (α := GraphColoringInstance) x = none := by
      rw [decode_pair, hp]
    simp [cutCoverDec, hd, valid, hp]
  | some pr =>
    obtain ⟨p, s⟩ := pr
    have he := (Cslib.CookLevin.undelimit_eq_some_iff x p s).mp hp
    subst x
    cases hq : undelimit s with
    | none =>
      have hd : bitDecode (α := GraphColoringInstance) (delimit p ++ s) = none := by
        rw [decode_pair, undelimit_delimit]
        dsimp only
        rw [decode_pair, hq]
        dsimp only
        cases bitDecode (α := ℕ) p <;> rfl
      simp [cutCoverDec, hd, valid, field_delimit, undelimit_delimit, hq]
    | some qr =>
      obtain ⟨q, r⟩ := qr
      have hs := (Cslib.CookLevin.undelimit_eq_some_iff s q r).mp hq
      subst s
      rw [← List.append_assoc]
      cases hd : bitDecode (α := List (ℕ × ℕ)) q with
      | none =>
        simp only [cutCoverDec, GraphColoring.graphColoringDec, reduce_fields, decode_fields,
          hd, Option.map_none, Bool.false_eq_true, and_false]
      | some es =>
        let i : GraphColoringInstance :=
          (Computability.decodeNat p, es, Computability.decodeNat r)
        have hi :
            bitDecode (α := GraphColoringInstance) (delimit p ++ delimit q ++ r) = some i := by
          rw [decode_fields, hd]
          rfl
        have ht : es.length ≤ (delimit p ++ delimit q ++ r).length :=
          Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hi
        simp only [cutCoverDec, GraphColoring.graphColoringDec, reduce_fields, decode_fields,
          hd, Option.map_some, Computability.decode_encodeNat, decide_eq_true_eq]
        have hv : valid (delimit p ++ delimit q ++ r) = true := by
          simp [valid, field_delimit, undelimit_delimit, List.append_assoc]
        rw [hv]
        simp only [true_and]
        change (WellFormed i ∧ CutCoverFeasible i) ↔
          WellFormed i ∧ (Graph i).Colorable
            (2 ^ min i.2.2 (delimit p ++ delimit q ++ r).length)
        constructor
        · rintro ⟨hw, hf⟩
          refine ⟨hw, ?_⟩
          exact (feasible_iff_colorable _).mp ((feasible_clamp i hw _ ht).mp hf)
        · rintro ⟨hw, hc⟩
          exact ⟨hw, (feasible_clamp i hw _ ht).mpr ((feasible_iff_colorable _).mpr hc)⟩

private def verify (q : List Bool × List Bool) : Bool :=
  valid q.1 && GraphColoring.Verification.gcCheck (reduce q.1) q.2

private theorem polyVerify : IsPolyTime verify :=
  polyCombinePair (isPolyTime_fst.comp polyValid)
    (polyReduce.map_fst.comp GraphColoring.Verification.isPolyTime_gcCheck)

/-- **CUT COVER belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem cutCover_mem_NP :
    cutCoverDec ∈ Cslib.Complexity.NP
    := by
  obtain ⟨q, hq⟩ := polyReduce.length_bound
  refine ⟨Polynomial.C 15 * (q + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨hv, hc⟩ := (reduction_correct x).mp hx
    obtain ⟨w, hw, ha⟩ := (GraphColoring.Verification.graphColoringDec_iff (reduce x)).mp hc
    refine ⟨w, ?_, ?_⟩
    · rw [GraphColoring.Verification.eval_witnessBound] at hw
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_one]
      nlinarith [hq x]
    · simpa [verify, hv] using ha
  · rintro ⟨w, -, ha⟩
    have ha' : valid x = true ∧ GraphColoring.Verification.gcCheck (reduce x) w = true := by
      simpa only [verify, Bool.and_eq_true] using ha
    apply (reduction_correct x).mpr
    refine ⟨ha'.1, ?_⟩
    cases hd : bitDecode (α := GraphColoringInstance) (reduce x) with
    | none => simp [GraphColoring.Verification.gcCheck, hd] at ha'
    | some i =>
      cases hw : bitDecode (α := List (ℕ × ℕ)) w with
      | none => simp [GraphColoring.Verification.gcCheck, hw] at ha'
      | some cs =>
        obtain ⟨n, es, k⟩ := i
        have hok : GraphColoring.Verification.ok n k es cs = true := by
          simpa [GraphColoring.Verification.gcCheck, hd, hw] using ha'.2
        have hs := GraphColoring.Verification.sound hok
        simpa [GraphColoring.graphColoringDec, hd] using hs

end MetaMathlibExt.Complexity.NPComplete.CutCover
