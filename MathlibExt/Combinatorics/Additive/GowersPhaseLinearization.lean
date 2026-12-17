/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi
import MathlibExt.Combinatorics.Additive.Bogolyubov
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linearization of phase-derivative graphs over `𝔽₅`

This is the finite-field argument of Green and Tao, *An inverse theorem for the Gowers
`U³(G)` norm*, arXiv:math/0503014, Proposition 6.1. For the modelling step (Lemma 6.2) we
use a maximal subspace disjoint from the nonzero vertical differences. In its quotient every
nonzero line meets the image of those differences, giving the same size bound as the random
linear map in the paper.
-/

open Finset
open scoped Pointwise BigOperators

namespace MathlibExt.Combinatorics.Additive.GowersNorm

local notation "F" => ZMod 5

section Character

variable {E : Type*} [AddCommGroup E] [Module (ZMod 5) E] [Finite E]

/-- Additive characters on a finite `𝔽₅`-vector space are linear forms followed by the standard
additive character of `𝔽₅`. -/
public theorem exists_zmodFive_dual_equiv :
    ∃ e : Module.Dual (ZMod 5) E ≃+ AddChar E ℂ,
      ∀ p x, e p x = ZMod.stdAddChar (p x) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let := Fintype.ofFinite E
  let : Module.Finite F E := Module.Finite.of_finite
  let : Module.Finite F (Module.Dual F E) := inferInstance
  let : Finite (Module.Dual F E) := Finite.of_injective
    (fun l : Module.Dual F E => (l : E → F)) DFunLike.coe_injective
  let := Fintype.ofFinite (Module.Dual F E)
  let L : Module.Dual F E →+ AddChar E ℂ :=
    { toFun := fun p => (ZMod.stdAddChar (N := 5)).compAddMonoidHom p.toAddMonoidHom
      map_zero' := by ext x; exact ZMod.stdAddChar.map_zero_eq_one
      map_add' := by intro p q; ext x; exact ZMod.stdAddChar.map_add_eq_mul (p x) (q x) }
  have hL : Function.Injective L := by
    intro p q h
    ext x
    exact ZMod.injective_stdAddChar (congrArg (fun χ : AddChar E ℂ => χ x) h)
  have hc : Fintype.card (Module.Dual F E) = Fintype.card (AddChar E ℂ) := by
    rw [AddChar.card_eq, ← Nat.card_eq_fintype_card (α := Module.Dual F E),
      ← Nat.card_eq_fintype_card (α := E)]
    have hD := Module.natCard_eq_pow_finrank (K := ZMod 5) (V := Module.Dual (ZMod 5) E)
    have hE := Module.natCard_eq_pow_finrank (K := ZMod 5) (V := E)
    rw [Subspace.dual_finrank_eq] at hD
    exact hD.trans hE.symm
  exact ⟨AddEquiv.ofBijective L ((Fintype.bijective_iff_injective_and_card L).mpr ⟨hL, hc⟩),
    fun _ _ => rfl⟩

end Character

section Modelling

variable {E B : Type*} [AddCommGroup E] [AddCommGroup B] [Module F B]
  [DecidableEq E] [DecidableEq B]

private theorem exists_large_fiber {α β : Type*} [DecidableEq β]
    (A : Finset α) (hA : A.Nonempty) (f : α → β) :
    ∃ y ∈ A.image f, A.card ≤ (A.image f).card * (A.filter (fun x => f x = y)).card := by
  let C := A.image f
  obtain ⟨y, hy, hmax⟩ := exists_max_image C (fun y => (A.filter (fun x => f x = y)).card)
    (hA.image f)
  refine ⟨y, hy, ?_⟩
  calc
    A.card = ∑ c ∈ C, (A.filter (fun x => f x = c)).card := by
      rw [Finset.sum_card_fiberwise_eq_card_filter, filter_eq_self.2]
      exact fun x hx => mem_image_of_mem f hx
    _ ≤ ∑ _ ∈ C, (A.filter (fun x => f x = y)).card := Finset.sum_le_sum hmax
    _ = _ := by simp [C]

omit [DecidableEq B] in
private theorem exists_separating_submodule [Finite B] (D : Finset B) (hD : 0 ∈ D) :
    ∃ P : Submodule F B, (∀ b ∈ D, b ∈ P → b = 0) ∧ Nat.card (B ⧸ P) ≤ 5 * D.card := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Finite (Submodule F B) := Finite.of_injective (fun P : Submodule F B => (P : Set B))
    SetLike.coe_injective
  let := Fintype.ofFinite (Submodule F B)
  let := Fintype.ofFinite B
  let : FiniteDimensional F B := Module.Finite.of_finite
  let good (P : Submodule F B) : Prop := ∀ b ∈ D, b ∈ P → b = 0
  let C := univ.filter good
  have hC : C.Nonempty := ⟨⊥, mem_filter.mpr ⟨mem_univ _, by simp [good]⟩⟩
  obtain ⟨P, hP, hmax⟩ := exists_max_image C (fun P => Module.finrank F P) hC
  have hp : good P := (mem_filter.mp hP).2
  refine ⟨P, hp, ?_⟩
  let := Fintype.ofSurjective P.mkQ P.mkQ_surjective
  let q : F × D → (B ⧸ P) := fun p => p.1 • P.mkQ p.2
  have hq : Function.Surjective q := by
    intro y
    by_cases hy : y = 0
    · exact ⟨(0, ⟨0, hD⟩), by simp [q, hy]⟩
    obtain ⟨x, rfl⟩ := P.mkQ_surjective y
    let Q := P ⊔ Submodule.span F {x}
    have hPQ : P < Q := by
      refine lt_of_le_of_ne le_sup_left fun h => hy ?_
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, h]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
    have hnQ : ¬ good Q := by
      intro hg
      have hfin : Module.finrank F P < Module.finrank F Q := Submodule.finrank_lt_finrank_of_lt hPQ
      have hm : Q ∈ C := mem_filter.mpr ⟨mem_univ _, hg⟩
      exact hfin.not_ge (hmax Q hm)
    unfold good at hnQ
    push Not at hnQ
    obtain ⟨d, hd, hdQ, hd0⟩ := hnQ
    obtain ⟨v, hv, w, hw, he⟩ := Submodule.mem_sup.mp hdQ
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hqd : P.mkQ d = r • P.mkQ x := by
      have hv0 : P.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero P).mpr hv
      rw [← he, map_add, map_smul, hv0, zero_add]
    have hr : r ≠ 0 := by
      intro h
      apply hd0
      apply hp d hd
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, hqd, h, zero_smul]
    refine ⟨(r⁻¹, ⟨d, hd⟩), ?_⟩
    change r⁻¹ • P.mkQ d = P.mkQ x
    rw [hqd, smul_smul, inv_mul_cancel₀ hr, one_smul]
  simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, Fintype.card_coe] using
    Fintype.card_le_of_surjective q hq

private theorem add_mem_mixed {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G}
    {i j k l : ℕ} {x y : G} (hx : x ∈ i • A - j • A) (hy : y ∈ k • A - l • A) :
    x + y ∈ (i + k) • A - (j + l) • A := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hx
  obtain ⟨c, hc, d, hd, rfl⟩ := mem_sub.mp hy
  rw [add_nsmul, add_nsmul, show a - b + (c - d) = a + c - (b + d) by abel]
  exact sub_mem_sub (add_mem_add ha hc) (add_mem_add hb hd)

private theorem sub_mem_mixed {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G}
    {i j k l : ℕ} {x y : G} (hx : x ∈ i • A - j • A) (hy : y ∈ k • A - l • A) :
    x - y ∈ (i + l) • A - (j + k) • A := by
  obtain ⟨c, hc, d, hd, rfl⟩ := mem_sub.mp hy
  have hy' : -(c - d) ∈ l • A - k • A := by rw [neg_sub]; exact sub_mem_sub hd hc
  simpa only [sub_eq_add_neg] using add_mem_mixed hx hy'

private theorem mixed_pad {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G}
    (hA : A.Nonempty) (i j k : ℕ) : i • A - j • A ⊆ (i + k) • A - (j + k) • A := by
  intro x hx
  have h : (k • A).Nonempty := hA.nsmul
  obtain ⟨y, hy⟩ := h
  have hz : (0 : G) ∈ k • A - k • A := by rw [← sub_self y]; exact sub_mem_sub hy hy
  simpa only [add_zero] using add_mem_mixed hx hz

private theorem map_of_mem_nsmul_eq {G H : Type*} [AddCommGroup G] [DecidableEq G] [AddCommGroup H]
    (q : G →+ H) {A : Finset G} {c : H} (hc : ∀ x ∈ A, q x = c) (n : ℕ) :
    ∀ x ∈ n • A, q x = n • c := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro x hx
    rw [succ_nsmul] at hx ⊢
    obtain ⟨v, hv, w, hw, rfl⟩ := mem_add.mp hx
    rw [map_add, ih v hv, hc w hw]

private theorem exists_model_graph [Fintype E] [Finite B] {A : Finset (E × B)} (hA : A.Nonempty)
    (hinj : Set.InjOn Prod.fst (A : Set (E × B))) {K : ℝ} (hK : 0 < K)
    (hl : (Fintype.card E : ℝ) ≤ K * A.card)
    (hu : ((9 • A - 8 • A).card : ℝ) ≤ K * Fintype.card E) :
    ∃ A' : Finset (E × B), A' ⊆ A ∧ (Fintype.card E : ℝ) ≤ (5 * K ^ 3) * A'.card ∧
      Set.InjOn Prod.fst (↑(4 • A' - 4 • A') : Set (E × B)) := by
  classical
  let D : Finset B := ((8 • A - 8 • A).filter (fun z : E × B => z.1 = 0)).image Prod.snd
  have hD (b : B) : b ∈ D ↔ (0, b) ∈ 8 • A - 8 • A := by
    simp only [D, mem_image, mem_filter, Prod.exists]
    constructor
    · rintro ⟨x, v, ⟨hv, rfl⟩, rfl⟩; exact hv
    · exact fun h => ⟨0, b, ⟨h, rfl⟩, rfl⟩
  have hD0 : 0 ∈ D := by
    obtain ⟨z, hz⟩ := hA.nsmul (n := 8)
    apply (hD 0).mpr
    change (0 : E × B) ∈ _
    simpa only [sub_self] using sub_mem_sub hz hz
  have hcard : A.card * D.card ≤ (9 • A - 8 • A).card := by
    rw [← card_product]
    refine card_le_card_of_injOn (fun p : (E × B) × B => (p.1.1, p.1.2 + p.2)) ?_ ?_
    · rintro ⟨⟨x, y⟩, d⟩ hp
      obtain ⟨ha, hd⟩ := mem_product.mp hp
      have ha' : (x, y) ∈ (1 : ℕ) • A - (0 : ℕ) • A := by simpa using ha
      have hh := add_mem_mixed ha' ((hD d).mp hd)
      change (x, y + d) ∈ (9 • A - 8 • A : Finset (E × B))
      simpa only [Prod.mk_add_mk, add_zero] using hh
    · rintro ⟨⟨x, y⟩, d⟩ hp ⟨⟨x', y'⟩, d'⟩ hp' he
      have hx : x = x' := congrArg Prod.fst he
      have hxy := hinj (mem_product.mp hp).1 (mem_product.mp hp').1 hx
      cases hxy
      have hd : d = d' := add_left_cancel (congrArg Prod.snd he)
      subst d'; rfl
  have hAN : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hDK : (D.card : ℝ) ≤ K ^ 2 := by
    apply le_of_mul_le_mul_left (a := (A.card : ℝ)) _ hAN
    calc
      _ ≤ ((9 • A - 8 • A).card : ℝ) := by exact_mod_cast hcard
      _ ≤ K * Fintype.card E := hu
      _ ≤ K * (K * A.card) := mul_le_mul_of_nonneg_left hl hK.le
      _ = _ := by ring
  obtain ⟨P, hP, hpD⟩ := exists_separating_submodule D hD0
  let q : E × B →+ (B ⧸ P) := P.mkQ.toAddMonoidHom.comp (AddMonoidHom.snd E B)
  obtain ⟨c, _, hA'⟩ := exists_large_fiber A hA q
  let A' := A.filter (fun z => q z = c)
  have hsubset : A' ⊆ A := filter_subset _ _
  have hPcard : ((A.image q).card : ℝ) ≤ 5 * K ^ 2 := by
    let := Fintype.ofFinite B
    let := Fintype.ofSurjective P.mkQ P.mkQ_surjective
    have hC : (A.image q).card ≤ Nat.card (B ⧸ P) := by
      rw [Nat.card_eq_fintype_card]; exact Finset.card_le_univ _
    exact (Nat.cast_le.mpr (hC.trans hpD)).trans (by push_cast; gcongr)
  refine ⟨A', hsubset, ?_, ?_⟩
  · calc
      _ ≤ K * A.card := hl
      _ ≤ K * ((A.image q).card * (A'.card : ℝ)) := mul_le_mul_of_nonneg_left (by
        exact_mod_cast hA') hK.le
      _ ≤ K * ((5 * K ^ 2) * (A'.card : ℝ)) := by gcongr
      _ = _ := by ring
  · intro z hz z' hz' he
    change z ∈ (4 • A' - 4 • A' : Finset (E × B)) at hz
    change z' ∈ (4 • A' - 4 • A' : Finset (E × B)) at hz'
    have hmem := sub_mem_mixed hz hz'
    have hsub : z - z' ∈ 8 • A - 8 • A := mem_of_subset
      (sub_subset_sub (nsmul_le_nsmul_right hsubset 8) (nsmul_le_nsmul_right hsubset 8)) hmem
    have hzero (u : E × B) (hu : u ∈ 4 • A' - 4 • A') : q u = 0 := by
      obtain ⟨v, hv, w, hw, rfl⟩ := mem_sub.mp hu
      have hq' := map_of_mem_nsmul_eq q (A := A') (fun _ h => (mem_filter.mp h).2) 4
      rw [map_sub, hq' v hv, hq' w hw, sub_self]
    have hd : z.2 - z'.2 ∈ D := by
      apply (hD _).mpr
      convert hsub using 1
      exact Prod.ext (by change 0 = z.1 - z'.1; simp [he]) rfl
    have hPmem : z.2 - z'.2 ∈ P := by
      have hq0 : q (z - z') = 0 := by rw [map_sub, hzero z hz, hzero z' hz', sub_zero]
      exact (Submodule.Quotient.mk_eq_zero P).mp hq0
    exact Prod.ext he (sub_eq_zero.mp (hP _ hd hPmem))

end Modelling

section Linearization

variable {E : Type*} [AddCommGroup E] [Module (ZMod 5) E] [Fintype E]

open Classical in
private theorem exists_large_affine_fiber {B : Type*} [AddCommGroup B] [Module F B] [Finite B]
    [DecidableEq E] [DecidableEq B] (U : Finset (E × B)) (hU : U.Nonempty)
    (V : Submodule F E) (M : V →ₗ[F] B)
    (hm : ∀ h : V, ((h : E), M h) ∈ 2 • U - 2 • U) {K : ℝ} (hK : 0 < K)
    (hl : (Fintype.card E : ℝ) ≤ (5 * K ^ 3) * U.card)
    (hu : ((3 • U - 2 • U).card : ℝ) ≤ K * Fintype.card E) :
    ∃ z₀ : E × B, ∃ S : Finset V, (Nat.card V : ℝ) ≤ (5 * K ^ 4) * S.card ∧
      ∀ h ∈ S, z₀ + ((h : E), M h) ∈ U := by
  classical
  let L : V →ₗ[F] E × B := V.subtype.prod M
  let Z := LinearMap.range L
  let T : Finset (E × B) := (univ : Finset V).image L + U
  let C := U.image Z.mkQ
  have hLC : ∀ h : V, Z.mkQ (L h) = 0 := fun h =>
    (Submodule.Quotient.mk_eq_zero Z).mpr (LinearMap.mem_range_self L h)
  have hT : T ⊆ 3 • U - 2 • U := by
    intro t ht
    obtain ⟨v, hv, u, hu, rfl⟩ := mem_add.mp ht
    obtain ⟨h, _, rfl⟩ := mem_image.mp hv
    have hu' : u ∈ (1 : ℕ) • U - (0 : ℕ) • U := by simpa using hu
    have hh : L h ∈ (2 : ℕ) • U - (2 : ℕ) • U := hm h
    simpa using add_mem_mixed hh hu'
  have hC : C.card * Fintype.card V ≤ T.card := by
    have hbound (c : (E × B) ⧸ Z) (hc : c ∈ C) :
        Fintype.card V ≤ (T.filter fun u => Z.mkQ u = c).card := by
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hc
      rw [← Finset.card_univ]
      refine card_le_card_of_injOn (fun h : V => L h + u) ?_ ?_
      · intro h _
        apply mem_filter.mpr
        exact ⟨add_mem_add (mem_image_of_mem _ (mem_univ _)) hu,
          by rw [map_add, hLC, zero_add]⟩
      · intro h _ h' _ he
        apply Subtype.ext
        exact congrArg Prod.fst (add_right_cancel he)
    calc
      _ = ∑ _ ∈ C, Fintype.card V := by simp
      _ ≤ ∑ c ∈ C, (T.filter fun u => Z.mkQ u = c).card := Finset.sum_le_sum hbound
      _ ≤ T.card := (Finset.sum_card_fiberwise_eq_card_filter T C
        (fun u : E × B => Z.mkQ u)).le.trans (card_filter_le _ _)
  obtain ⟨c, hc, hfib⟩ := exists_large_fiber U hU Z.mkQ
  obtain ⟨z₀, hz₀, he₀⟩ := mem_image.mp hc
  let S : Finset V := univ.filter (fun h : V => z₀ + L h ∈ U)
  have hS : U.filter (fun u => Z.mkQ u = c) ⊆ S.image (fun h => z₀ + L h) := by
    intro z hz
    obtain ⟨hzU, hzc⟩ := mem_filter.mp hz
    have hmem : z - z₀ ∈ Z := by
      apply (Submodule.Quotient.mk_eq_zero Z).mp
      change Z.mkQ (z - z₀) = 0
      rw [map_sub, hzc, he₀, sub_self]
    obtain ⟨h, hh⟩ := hmem
    have hh' : z₀ + L h = z := by rw [hh]; abel
    exact mem_image.mpr ⟨h, mem_filter.mpr ⟨mem_univ _, hh' ▸ hzU⟩, hh'⟩
  have hcard : U.card ≤ C.card * S.card := hfib.trans
    (Nat.mul_le_mul_left _ ((card_le_card hS).trans card_image_le))
  have hn : 0 < (Fintype.card E : ℝ) := by positivity
  refine ⟨z₀, S, ?_, fun h hh => (mem_filter.mp hh).2⟩
  rw [Nat.card_eq_fintype_card]
  apply le_of_mul_le_mul_left (a := (Fintype.card E : ℝ)) _ hn
  calc
    _ ≤ (5 * K ^ 3) * (U.card * (Fintype.card V : ℝ)) := by
      linarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]
    _ ≤ (5 * K ^ 3) * ((C.card * Fintype.card V : ℝ) * S.card) := by
      have hh : (U.card : ℝ) ≤ C.card * S.card := by exact_mod_cast hcard
      refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hh (by positivity :
        0 ≤ (Fintype.card V : ℝ))).trans (le_of_eq (by ring))) (by positivity)
    _ ≤ (5 * K ^ 3) * ((K * Fintype.card E) * S.card) := by
      have hh : (C.card : ℝ) * Fintype.card V ≤ (T.card : ℝ) := by exact_mod_cast hC
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (hh.trans ((Nat.cast_le.mpr (card_le_card hT)).trans hu)) (by positivity)) (by positivity)
    _ = _ := by ring

open Classical in
/-- A graph in `E × E*` having at least `|E| / K` points and `|9A − 8A| ≤ K |E|` agrees
with an affine linear map on at least a `1 / (5 K⁴)` fraction of a coset of a subspace of
codimension at most `25 K⁶`. This is the linearization in Proposition 6.1 of Green and Tao
(arXiv:math/0503014), using the annihilator of the large spectrum in Bogolyubov's lemma. -/
public theorem exists_affine_agreement_of_small_growth [DecidableEq E]
    [DecidableEq (Module.Dual (ZMod 5) E)] (A : Finset (E × Module.Dual (ZMod 5) E))
    (hA : A.Nonempty) (hinj : Set.InjOn Prod.fst (A : Set (E × Module.Dual (ZMod 5) E)))
    {K : ℝ} (hK : 0 < K) (hl : (Fintype.card E : ℝ) ≤ K * A.card)
    (hu : ((9 • A - 8 • A).card : ℝ) ≤ K * Fintype.card E) :
    ∃ (V : Submodule (ZMod 5) E) (M : V →ₗ[ZMod 5] Module.Dual (ZMod 5) E)
      (z₀ : E × Module.Dual (ZMod 5) E) (T : Finset V),
      (Module.finrank (ZMod 5) (E ⧸ V) : ℝ) ≤ 25 * K ^ 6 ∧
      (Nat.card V : ℝ) ≤ (5 * K ^ 4) * T.card ∧
      ∀ h ∈ T, z₀ + ((h : E), M h) ∈ A := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let B := Module.Dual F E
  let : Finite B := Finite.of_injective (fun l : B => (l : E → F)) DFunLike.coe_injective
  obtain ⟨U, hUA, hUcard, hUinj⟩ := exists_model_graph hA hinj hK hl hu
  have hU : U.Nonempty := by
    by_contra! h
    rw [h, card_empty, Nat.cast_zero, mul_zero] at hUcard
    exact (not_le_of_gt (by positivity : 0 < (Fintype.card E : ℝ))) hUcard
  have hUfst : Set.InjOn Prod.fst (U : Set (E × B)) := fun _ h _ h' => hinj (hUA h) (hUA h')
  let H := U.image Prod.fst
  have hH : H.Nonempty := hU.image _
  have hHcard : H.card = U.card := card_image_of_injOn hUfst
  obtain ⟨S, hcard, hsum⟩ := exists_characters_for_two_sub_two H hH
  obtain ⟨e, he⟩ := exists_zmodFive_dual_equiv (E := E)
  let D : E →ₗ[F] (S → F) := LinearMap.pi fun χ : S => e.symm χ
  let V := LinearMap.ker D
  have hVdim : Module.finrank F (E ⧸ V) ≤ S.card := by
    rw [D.quotKerEquivRange.finrank_eq]
    exact (Submodule.finrank_le D.range).trans (by simp [Module.finrank_fintype_fun_eq_card])
  have hdim : (Module.finrank F (E ⧸ V) : ℝ) ≤ 25 * K ^ 6 := by
    refine (Nat.cast_le.mpr hVdim).trans ?_
    have hp : 0 < (H.card : ℝ) ^ 2 := by rw [hHcard]; positivity
    apply le_of_mul_le_mul_right (a := (H.card : ℝ) ^ 2) _ hp
    refine hcard.trans ?_
    rw [hHcard]
    calc
      _ ≤ ((5 * K ^ 3) * (U.card : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hUcard 2
      _ = _ := by ring
  have hExist (h : V) : ∃ b : B, ((h : E), b) ∈ 2 • U - 2 • U := by
    obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, x₄, hx₄, hs⟩ := hsum h (fun χ hχ => by
      have hz : (e.symm χ) (h : E) = 0 :=
        congrFun (LinearMap.mem_ker.mp h.property) (⟨χ, hχ⟩ : S)
      have hχ' : e (e.symm χ) = χ := e.apply_symm_apply χ
      rw [← hχ', he, hz, AddChar.map_zero_eq_one, Complex.one_re]
      exact zero_le_one)
    obtain ⟨u₁, hu₁, rfl⟩ := mem_image.mp hx₁
    obtain ⟨u₂, hu₂, rfl⟩ := mem_image.mp hx₂
    obtain ⟨u₃, hu₃, rfl⟩ := mem_image.mp hx₃
    obtain ⟨u₄, hu₄, rfl⟩ := mem_image.mp hx₄
    have hm : u₁ + u₂ - (u₃ + u₄) ∈ (2 : ℕ) • U - (2 : ℕ) • U := by
      rw [two_nsmul]
      exact sub_mem_sub (add_mem_add hu₁ hu₂) (add_mem_add hu₃ hu₄)
    refine ⟨(u₁ + u₂ - (u₃ + u₄)).2, ?_⟩
    convert hm using 1
    exact Prod.ext (hs.trans (by change _ = u₁.1 + u₂.1 - (u₃.1 + u₄.1); abel)) rfl
  choose m hm using hExist
  have hpad := mixed_pad hU 2 2 2
  have hMadd (h k : V) : m (h + k) = m h + m k := by
    have ha := add_mem_mixed (hm h) (hm k)
    exact congrArg Prod.snd (hUinj (hpad (hm (h + k))) ha rfl)
  have hMzero : m 0 = 0 := by simpa [eq_comm (a := m 0)] using hMadd 0 0
  let mHom : V →+ B := { toFun := m, map_zero' := hMzero, map_add' := hMadd }
  let M : V →ₗ[F] B := mHom.toZModLinearMap 5
  have hsmall : ((3 • U - 2 • U).card : ℝ) ≤ K * Fintype.card E := by
    refine (Nat.cast_le.mpr (card_le_card ?_)).trans hu
    refine (sub_subset_sub (nsmul_le_nsmul_right hUA 3) (nsmul_le_nsmul_right hUA 2)).trans ?_
    exact mixed_pad hA 3 2 6
  obtain ⟨z₀, T, hTcard, hT⟩ := exists_large_affine_fiber U hU V M hm hK hUcard hsmall
  exact ⟨V, M, z₀, T, hdim, hTcard, fun h hh => hUA (hT h hh)⟩

end Linearization

end MathlibExt.Combinatorics.Additive.GowersNorm
