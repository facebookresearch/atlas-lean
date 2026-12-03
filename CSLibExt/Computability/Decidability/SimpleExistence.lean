/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.SpecialSets
import MathlibExt.Computability.RE
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat

/-!
# Existence of a simple set

Post's construction. Write `W_{e,s}` for the finite set of numbers on which the `e`-th program
is accepted at stage `s`, that is, `Nat.Partrec.Code.evaln s` returns `some` on it (the stage
bounds both the input and the recursion depth; it is not a count of execution steps). Call `x` *chosen for `e`* at stage `s` when
`s` is the first stage at which `W_{e,s}` contains a number above `2 e`, and `x` is the least such
number of `W_{e,s}`. The set `S` of all numbers chosen for some `e` is recursively enumerable,
because the condition "chosen for `e` at stage `s`" is primitive recursive. At most one number is
chosen for each `e`, and it exceeds `2 e`, so at most `n` of the numbers up to `2 n` lie in `S`
and the complement of `S` is infinite. Every infinite recursively enumerable set `W_e` contains a
number above `2 e`, hence a number chosen for `e`, so the complement of `S` contains no infinite
recursively enumerable subset.

## References

* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Ch. III, Theorem 3.1.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.SimpleSetExistenceWanted

open Cslib.Decidability Nat.Partrec

/-- Every recursively enumerable set of naturals is one of the sets `W_e`. -/
private theorem exists_enumRE_of_rePred {A : ℕ → Prop} (hA : REPred A) :
    ∃ e, ∀ n, enumRE e n ↔ A n := by
  have hRE' : Partrec (fun a : ℕ ↦ Part.assert (A a) (fun _ ↦ Part.some ())) := hA
  have hf' : Partrec (fun a : ℕ ↦
      (Part.assert (A a) (fun _ ↦ Part.some ())).map (fun _ ↦ (0 : ℕ))) :=
    hRE'.map (Computable.const (0 : ℕ)).to₂
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hf')
  refine ⟨Encodable.encode c, fun n ↦ ?_⟩
  change (Nat.Partrec.Code.eval
    (Denumerable.ofNat Nat.Partrec.Code (Encodable.encode c)) n).Dom ↔ A n
  rw [Denumerable.ofNat_encode, hc]
  change ((Part.assert (A n) (fun _ ↦ Part.some ())).map (fun _ ↦ (0 : ℕ))).Dom ↔ A n
  rw [Part.map_Dom]
  constructor
  · intro hDom
    obtain ⟨z, hz⟩ := Part.dom_iff_mem.1 hDom
    obtain ⟨h, -⟩ := Part.mem_assert_iff.1 hz
    exact h
  · intro h
    exact Part.dom_iff_mem.2 ⟨(), Part.mem_assert h (Part.mem_some_iff.2 rfl)⟩

/-- `T e s y` holds when `Nat.Partrec.Code.evaln s` returns `some` on the `e`-th program and the input `y`, that is, `y` lies in `W_{e,s}`. -/
private def T (e s y : ℕ) : Bool :=
  (Code.evaln s (Denumerable.ofNat Code e) y).isSome

private theorem T_bound {e s y : ℕ} (h : T e s y = true) : y < s := by
  unfold T at h
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 h
  exact Code.evaln_bound hz

private theorem T_mono {e s t y : ℕ} (hst : s ≤ t) (h : T e s y = true) : T e t y = true := by
  unfold T at h ⊢
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 h
  exact Option.isSome_iff_exists.2 ⟨z, Code.evaln_mono hst hz⟩

private theorem enumRE_iff_T {e y : ℕ} : enumRE e y ↔ ∃ s, T e s y = true := by
  unfold enumRE T
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨k, hk⟩ := Code.evaln_complete.1 hz
    exact ⟨k, Option.isSome_iff_exists.2 ⟨z, hk⟩⟩
  · rintro ⟨s, hs⟩
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hs
    exact ⟨z, Code.evaln_sound hz⟩

/-- `R x e s`: `x` is chosen for `e` at stage `s`. -/
private def R (x e s : ℕ) : Prop :=
  2 * e < x ∧ T e s x = true ∧ (∀ y < x, 2 * e < y → T e s y = false) ∧
    ∀ y < s, 2 * e < y → T e (s - 1) y = false

private instance (x e s : ℕ) : Decidable (R x e s) := by unfold R; infer_instance

private theorem R_unique_aux {x x' e s s' : ℕ} (h : R x e s) (h' : R x' e s') (hss : s ≤ s') :
    x = x' := by
  obtain ⟨h1, h2, h3, -⟩ := h
  obtain ⟨h1', h2', h3', h4'⟩ := h'
  rcases hss.lt_or_eq with hlt | rfl
  · have hx : x < s := T_bound h2
    have := h4' x (by omega) h1
    have := T_mono (t := s' - 1) (by omega) h2
    simp_all
  · rcases lt_trichotomy x x' with hlt | rfl | hgt
    · have := h3' x hlt h1
      simp_all
    · rfl
    · have := h3 x' hgt h1'
      simp_all

private theorem R_unique {x x' e s s' : ℕ} (h : R x e s) (h' : R x' e s') : x = x' := by
  rcases le_total s s' with hss | hss
  · exact R_unique_aux h h' hss
  · exact (R_unique_aux h' h hss).symm

/-- Bounded universal quantification with parameters is primitive recursive. -/
private theorem primrecPred_forall_lt {α : Type*} [Primcodable α] {p : α → ℕ → Prop}
    {b : α → ℕ} (hp : PrimrecPred fun q : α × ℕ ↦ p q.1 q.2) (hb : Primrec b) :
    PrimrecPred fun a ↦ ∀ y < b a, p a y := by
  have hg : Primrec fun a : α ↦ (List.range (b a)).map fun y ↦ (a, y) :=
    Primrec.list_map (Primrec.list_range.comp hb) Primrec.id
  refine PrimrecPred.of_eq ((PrimrecPred.forall_mem_list hp).comp hg) fun a ↦ ?_
  simp

private theorem primrec_T : Primrec fun q : ℕ × ℕ × ℕ ↦ T q.1 q.2.1 q.2.2 := by
  have h1 : Primrec fun q : ℕ × ℕ × ℕ ↦
      Code.evaln q.2.1 (Denumerable.ofNat Code q.1) q.2.2 :=
    Code.primrec_evaln.comp
      (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.snd)
        ((Primrec.ofNat Code).comp Primrec.fst)) (Primrec.snd.comp Primrec.snd))
  exact Primrec.option_isSome.comp h1

private theorem primrecPred_R : PrimrecPred fun q : ℕ × ℕ × ℕ ↦ R q.1 q.2.1 q.2.2 := by
  have hx : Primrec fun q : ℕ × ℕ × ℕ ↦ q.1 := Primrec.fst
  have he : Primrec fun q : ℕ × ℕ × ℕ ↦ q.2.1 := Primrec.fst.comp Primrec.snd
  have hs : Primrec fun q : ℕ × ℕ × ℕ ↦ q.2.2 := Primrec.snd.comp Primrec.snd
  have h2e : Primrec fun q : ℕ × ℕ × ℕ ↦ 2 * q.2.1 :=
    Primrec.nat_mul.comp (Primrec.const 2) he
  have hT : ∀ {f g h : ℕ × ℕ × ℕ → ℕ}, Primrec f → Primrec g → Primrec h →
      Primrec fun q ↦ T (f q) (g q) (h q) :=
    fun hf hg hh ↦ primrec_T.comp (Primrec.pair hf (Primrec.pair hg hh))
  have hTt : ∀ {f g h : ℕ × ℕ × ℕ → ℕ}, Primrec f → Primrec g → Primrec h →
      PrimrecPred fun q ↦ T (f q) (g q) (h q) = true :=
    fun hf hg hh ↦ Primrec.eq.comp (hT hf hg hh) (Primrec.const true)
  have hTf : ∀ {f g h : ℕ × ℕ × ℕ → ℕ}, Primrec f → Primrec g → Primrec h →
      PrimrecPred fun q ↦ T (f q) (g q) (h q) = false :=
    fun hf hg hh ↦ Primrec.eq.comp (hT hf hg hh) (Primrec.const false)
  have c1 : PrimrecPred fun q : ℕ × ℕ × ℕ ↦ 2 * q.2.1 < q.1 :=
    Primrec.nat_lt.comp h2e hx
  have c2 : PrimrecPred fun q : ℕ × ℕ × ℕ ↦ T q.2.1 q.2.2 q.1 = true := hTt he hs hx
  have c3 : PrimrecPred fun q : ℕ × ℕ × ℕ ↦ ∀ y < q.1, 2 * q.2.1 < y → T q.2.1 q.2.2 y = false := by
    refine primrecPred_forall_lt (p := fun q y ↦ 2 * q.2.1 < y → T q.2.1 q.2.2 y = false) ?_ hx
    have hq : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ ↦ q.2 := Primrec.snd
    have hq1 : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ ↦ q.1.2.1 := he.comp Primrec.fst
    have hq2 : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ ↦ q.1.2.2 := hs.comp Primrec.fst
    refine PrimrecPred.of_eq ((PrimrecPred.not
      (Primrec.nat_lt.comp (Primrec.nat_mul.comp (Primrec.const 2) hq1) hq)).or
      (Primrec.eq.comp (primrec_T.comp (Primrec.pair hq1 (Primrec.pair hq2 hq)))
        (Primrec.const false))) fun q ↦ by simp [imp_iff_not_or]
  have c4 : PrimrecPred fun q : ℕ × ℕ × ℕ ↦
      ∀ y < q.2.2, 2 * q.2.1 < y → T q.2.1 (q.2.2 - 1) y = false := by
    refine primrecPred_forall_lt
      (p := fun q y ↦ 2 * q.2.1 < y → T q.2.1 (q.2.2 - 1) y = false) ?_ hs
    have hq : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ ↦ q.2 := Primrec.snd
    have hq1 : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ ↦ q.1.2.1 := he.comp Primrec.fst
    have hq2 : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ ↦ q.1.2.2 - 1 :=
      Primrec.nat_sub.comp (hs.comp Primrec.fst) (Primrec.const 1)
    refine PrimrecPred.of_eq ((PrimrecPred.not
      (Primrec.nat_lt.comp (Primrec.nat_mul.comp (Primrec.const 2) hq1) hq)).or
      (Primrec.eq.comp (primrec_T.comp (Primrec.pair hq1 (Primrec.pair hq2 hq)))
        (Primrec.const false))) fun q ↦ by simp [imp_iff_not_or]
  exact c1.and (c2.and (c3.and c4))

/-- The set of chosen numbers. -/
private def S (x : ℕ) : Prop := ∃ e s, R x e s

private theorem rePred_S : REPred S := by
  have hR : REPred fun p : ℕ × (ℕ × ℕ) ↦ R p.1 p.2.1 p.2.2 := primrecPred_R.computablePred.to_re
  exact (MetaMathlibExt.REPred.exists (R := fun x (b : ℕ × ℕ) ↦ R x b.1 b.2) hR).of_eq
    fun x ↦ ⟨fun ⟨b, hb⟩ ↦ ⟨b.1, b.2, hb⟩, fun ⟨e, s, h⟩ ↦ ⟨(e, s), h⟩⟩

open Classical in
private theorem S_count (n : ℕ) :
    ((Finset.range (2 * n + 1)).filter (fun x ↦ S x)).card ≤ n := by
  classical
  have hch : ∀ x, ∃ e, S x → ∃ s, R x e s := fun x ↦ by
    by_cases h : S x
    · obtain ⟨e, s, hr⟩ := h
      exact ⟨e, fun _ ↦ ⟨s, hr⟩⟩
    · exact ⟨0, fun h' ↦ absurd h' h⟩
  choose f hf using hch
  have := Finset.card_le_card_of_injOn (s := (Finset.range (2 * n + 1)).filter (fun x ↦ S x))
    (t := Finset.range n) f (fun x hx ↦ by
      have hx' := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
      obtain ⟨s, hs⟩ := hf x hx'.2
      have hlt := hs.1
      have hxr := Finset.mem_range.1 hx'.1
      exact Finset.mem_coe.2 (Finset.mem_range.2 (by omega))) (fun x hx y hy hxy ↦ by
      have hx' := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
      have hy' := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
      obtain ⟨s, hs⟩ := hf x hx'.2
      obtain ⟨s', hs'⟩ := hf y hy'.2
      rw [← hxy] at hs'
      exact R_unique hs hs')
  simpa using this

private theorem S_compl_infinite : Set.Infinite {x | ¬ S x} := by
  classical
  intro hfin
  obtain ⟨c, hc⟩ : ∃ c : ℕ, ∀ n, ¬ S n → n < c := by
    obtain ⟨c, hc⟩ := Set.Finite.bddAbove hfin
    exact ⟨c + 1, fun n hn ↦ Nat.lt_succ_of_le (hc hn)⟩
  have hge : 2 * c + 1 - c ≤ ((Finset.range (2 * c + 1)).filter (fun x ↦ S x)).card := by
    have hnot : (Finset.range (2 * c + 1)).filter (fun x ↦ ¬ S x) ⊆ Finset.range c := by
      intro n hn
      obtain ⟨-, hnX⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_range.mpr (hc n hnX)
    have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * c + 1))
      (fun x ↦ S x)
    have h1 := Finset.card_le_card hnot
    simp only [Finset.card_range] at hsplit h1
    omega
  have := S_count c
  omega

private theorem S_meets {e y : ℕ} (hy : 2 * e < y) (hyT : enumRE e y) : ∃ x, enumRE e x ∧ S x := by
  classical
  have hex : ∃ s, ∃ y, 2 * e < y ∧ T e s y = true := by
    obtain ⟨s, hs⟩ := enumRE_iff_T.1 hyT
    exact ⟨s, y, hy, hs⟩
  have hex' : ∃ y, 2 * e < y ∧ T e (Nat.find hex) y = true := Nat.find_spec hex
  refine ⟨Nat.find hex', enumRE_iff_T.2 ⟨Nat.find hex, (Nat.find_spec hex').2⟩,
    e, Nat.find hex, (Nat.find_spec hex').1, (Nat.find_spec hex').2, fun z hz hz2 ↦ ?_,
    fun z hz hz2 ↦ ?_⟩
  · have := Nat.find_min hex' hz
    simpa [hz2] using this
  · by_contra hne
    have hT : T e (Nat.find hex - 1) z = true := by simpa using hne
    have hpos : 0 < Nat.find hex := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
      · have := T_bound hT
        omega
      · exact h0
    exact Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega) ⟨z, hz2, hT⟩

/-- **A simple set exists**: there is an RE set whose complement is immune,
by a finite-injury priority construction. Source: Soare, *Recursively
Enumerable Sets and Degrees*, Ch. III, Theorem 3.1 (Post's construction);
Rogers, *Theory of Recursive Functions and Effective Computability*,
§8.5. -/
theorem simple_exists : ∃ P : ℕ → Prop, Cslib.Decidability.Simple P := by
  refine ⟨S, rePred_S, S_compl_infinite, fun A hA hAP ↦ ?_⟩
  obtain ⟨e, he⟩ := exists_enumRE_of_rePred hA
  by_contra hinf
  obtain ⟨y, hy, hyg⟩ := Set.Infinite.exists_gt hinf (2 * e)
  obtain ⟨x, hx, hxS⟩ := S_meets hyg ((he y).2 hy)
  exact hAP x ((he x).1 hx) hxS

end Cslib.SimpleSetExistenceWanted
