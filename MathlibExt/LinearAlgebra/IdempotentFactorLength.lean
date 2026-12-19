/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel

/-!
# Sharp length of products of idempotent endomorphisms

The rank of `1 - A` is at most the sum of the nullities of the idempotent factors of `A`.
Each factor has nullity at most that of the product. Conversely, split off a projection onto
the range of `A`, preserving the kernel and enlarging the fixed space of the remaining map.
The subspace choice works over any field: two proper subspaces cannot cover a vector space.
-/

open Module

namespace Submodule

/-- Two subspaces of codimension at least `n` have a common disjoint subspace of dimension `n`. -/
private theorem exists_finrank_eq_disjoint_of_two
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (U W : Submodule K V) (n : ℕ)
    (hnU : n + finrank K U ≤ finrank K V) (hnW : n + finrank K W ≤ finrank K V) :
    ∃ X : Submodule K V, finrank K X = n ∧ Disjoint X U ∧ Disjoint X W := by
  induction n with
  | zero => exact ⟨⊥, finrank_bot K V, disjoint_bot_left, disjoint_bot_left⟩
  | succ n ih =>
    obtain ⟨X, hX, hU, hW⟩ := ih (by omega) (by omega)
    have proper (T : Submodule K V) (hT : n + 1 + finrank K T ≤ finrank K V) : T ⊔ X ≠ ⊤ := by
      intro heq
      have h := finrank_add_le_finrank_add_finrank T X
      rw [heq, finrank_top, hX] at h
      omega
    -- Apply the two-subgroup union lemma to the whole additive group of V.
    have hnot : ¬ ((⊤ : Submodule K V) : Set V) ⊆ (U ⊔ X : Submodule K V) ∪
        ((W ⊔ X : Submodule K V) : Set V) := by
      intro h
      rcases AddSubgroupClass.subset_union.mp h with h | h
      · exact proper U hnU (top_le_iff.mp h)
      · exact proper W hnW (top_le_iff.mp h)
    obtain ⟨v, -, hv⟩ := Set.not_subset.mp hnot
    obtain ⟨hvU, hvW⟩ := not_or.mp hv
    have hvX : v ∉ X := fun h => hvU ((le_sup_right : X ≤ U ⊔ X) h)
    refine ⟨X ⊔ span K {v}, (finrank_sup_span_singleton hvX).trans (by rw [hX]), ?_, ?_⟩
    · exact (hU.symm.disjoint_sup_right_of_disjoint_sup_left
        (disjoint_span_singleton_of_notMem hvU)).symm
    · exact (hW.symm.disjoint_sup_right_of_disjoint_sup_left
        (disjoint_span_singleton_of_notMem hvW)).symm

end Submodule

namespace Module.End
open LinearMap

/-- Enlarge the fixed space using a subspace disjoint from two prescribed subspaces. -/
private theorem exists_growth_subspace
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (A : Module.End K V) :
    ∃ D : Submodule K V, Disjoint D (ker A) ∧ Disjoint (D.map (1 - A)) (range A) ∧
      finrank K (ker (1 - A)) + min (finrank K (ker A))
        (finrank K (range A) - finrank K (ker (1 - A))) ≤ finrank K D := by
  let H := ker (1 - A)
  let W := H.comap A
  have fixed {h : V} (hh : h ∈ H) : A h = h := by
    change h - A h = 0 at hh
    exact (sub_eq_zero.mp hh).symm
  have hHU : H ≤ range A := fun h hh ↦ ⟨h, fixed hh⟩
  -- Restrict A to W: its range is H, and its kernel identifies with ker A.
  have hker : ker A ≤ W := A.ker_le_comap
  have hr := (A.comp W.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.map_comap_eq_self hHU,
    LinearMap.ker_comp, (Submodule.comapSubtypeEquivOfLe hker).finrank_eq] at hr
  have htotal := A.finrank_range_add_finrank_ker
  let n := min (finrank K (ker A)) (finrank K (range A) - finrank K H)
  have hU : n + finrank K (range A) ≤ finrank K V := by dsimp [n]; omega
  have hW : n + finrank K W ≤ finrank K V := by
    have := Submodule.finrank_mono hHU
    dsimp [n]; omega
  obtain ⟨X, hdim, hXU, hXW⟩ :=
    Submodule.exists_finrank_eq_disjoint_of_two (range A) W n hU hW
  refine ⟨H ⊔ X, Submodule.disjoint_def.mpr ?_, Submodule.disjoint_def.mpr ?_, ?_⟩
  · intro y hy hAy
    obtain ⟨h, hh, x, hx, rfl⟩ := Submodule.mem_sup.mp hy
    have hsum : h + A x = 0 := by simpa [map_add, fixed hh] using mem_ker.mp hAy
    have hxW : x ∈ W := by
      change A x ∈ H
      rw [eq_neg_of_add_eq_zero_right hsum]
      exact H.neg_mem hh
    have hx0 := Submodule.disjoint_def.mp hXW x hx hxW
    simpa [hx0] using hsum
  · intro y hy hyU
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨h, hh, x, hx, rfl⟩ := Submodule.mem_sup.mp hv
    have heq : (1 - A) (h + x) = x - A x := by
      rw [map_add, show (1 - A) h = 0 from hh, zero_add]
      rfl
    rw [heq] at hyU ⊢
    have hxU : x ∈ range A := by
      simpa using (range A).add_mem hyU (show A x ∈ range A from ⟨x, rfl⟩)
    simp [Submodule.disjoint_def.mp hXU x hx hxU]
  · have hd := H.finrank_sup_add_finrank_inf_eq X
    have hdj : Disjoint H X := hXU.symm.mono_left hHU
    rw [hdj.eq_bot, finrank_bot, add_zero, hdim] at hd
    exact hd.ge


private theorem projection_factorization_step {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (A : Module.End K V) (D : Submodule K V)
    (hker : Disjoint D (ker A)) (hrange : Disjoint (D.map (1 - A)) (range A)) :
    ∃ P B : Module.End K V, P * P = P ∧ range P = range A ∧ P * B = A ∧
      ker B = ker A ∧ D ≤ ker (1 - B) := by
  obtain ⟨S, hS, hSU⟩ := hrange.exists_isCompl
  obtain ⟨T, hT, hTD⟩ := hker.symm.exists_isCompl
  let P := (range A).projection S hSU.symm
  let Q := D.projection T hTD.symm
  let B := A + (1 - A) * Q
  have hPB : P * B = A := by
    apply LinearMap.ext
    intro x
    change P (A x + (1 - A) (Q x)) = A x
    have hleft : P (A x) = A x :=
      Submodule.projection_apply_of_mem_left hSU.symm ⟨x, rfl⟩
    have hright : P ((1 - A) (Q x)) = 0 :=
      Submodule.projection_apply_of_mem_right hSU.symm
        (hS ⟨Q x, Submodule.projection_apply_mem hTD.symm x, rfl⟩)
    rw [map_add, hleft, hright, add_zero]
  refine ⟨P, B, Submodule.isIdempotentElem_projection hSU.symm,
    Submodule.range_projection hSU.symm, hPB, le_antisymm ?_ ?_, ?_⟩
  · intro x hx
    have hBx : B x = 0 := hx
    change A x = 0
    rw [← hPB]
    change P (B x) = 0
    rw [hBx, map_zero]
  · intro x hx
    have hAx : A x = 0 := hx
    have hQx : Q x = 0 := Submodule.projection_apply_of_mem_right hTD.symm (hT hx)
    change A x + (1 - A) (Q x) = 0
    rw [hAx, hQx, map_zero, add_zero]
  · intro x hx
    have hQx : Q x = x := Submodule.projection_apply_of_mem_left hTD.symm hx
    change x - (A x + (Q x - A (Q x))) = 0
    rw [hQx, add_comm (A x), sub_add_cancel, sub_self]

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Subadditivity of the rank of `1 - A` under multiplication. -/
private theorem finrank_range_one_sub_mul_le (P Q : End K V) :
    finrank K (1 - P * Q).range ≤ finrank K (1 - P).range + finrank K (1 - Q).range := by
  have hle : (1 - P * Q).range ≤ (1 - P).range ⊔ (1 - Q).range := by
    rintro _ ⟨x, rfl⟩
    refine Submodule.mem_sup.mpr ⟨(1 - P) (Q x), ⟨Q x, rfl⟩, (1 - Q) x, ⟨x, rfl⟩, ?_⟩
    change (Q x - P (Q x)) + (x - Q x) = x - P (Q x)
    abel
  exact (Submodule.finrank_mono hle).trans <|
    (Nat.le_add_right _ _).trans_eq ((1 - P).range.finrank_sup_add_finrank_inf_eq (1 - Q).range)

omit [FiniteDimensional K V] in
private theorem ker_le_range_one_sub (A : End K V) : A.ker ≤ (1 - A).range := by
  intro x hx
  refine ⟨x, ?_⟩
  change x - A x = x
  rw [LinearMap.mem_ker.mp hx, sub_zero]

omit [FiniteDimensional K V] in
/-- For an idempotent, the defect map has image exactly the kernel. -/
private theorem range_one_sub_eq_ker_of_idempotent (P : End K V) (hP : P * P = P) :
    (1 - P).range = P.ker := by
  refine le_antisymm ?_ (ker_le_range_one_sub P)
  rintro _ ⟨x, rfl⟩
  change P (x - P x) = 0
  have hx : P (P x) = P x := DFunLike.congr_fun hP x
  rw [map_sub, hx, sub_self]

/-- The rank of a product is at most the rank of each of its factors. -/
private theorem finrank_range_prod_le_of_mem (L : List (End K V)) {P : End K V} (hp : P ∈ L) :
    finrank K L.prod.range ≤ finrank K P.range := by
  induction L with
  | nil => simp at hp
  | cons Q L ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp hp with rfl | hp
    · apply Submodule.finrank_mono
      rintro _ ⟨x, rfl⟩
      exact ⟨L.prod x, rfl⟩
    · refine le_trans ?_ (ih hp)
      change finrank K (Q.comp L.prod).range ≤ finrank K L.prod.range
      rw [LinearMap.range_comp]
      exact Submodule.finrank_map_le Q _

private theorem finrank_range_one_sub_list_prod_le (L : List (End K V)) (d : ℕ)
    (h : ∀ P ∈ L, P * P = P ∧ finrank K P.ker ≤ d) :
    finrank K (1 - L.prod).range ≤ L.length * d := by
  induction L with
  | nil =>
    change finrank K ((1 : End K V) - 1).range ≤ 0 * _
    rw [sub_self, LinearMap.range_zero, finrank_bot, Nat.zero_mul]
  | cons P L ih =>
    obtain ⟨hP, hk⟩ := h P List.mem_cons_self
    have ht := ih (fun Q hQ => h Q (List.mem_cons_of_mem P hQ))
    rw [List.prod_cons, List.length_cons, Nat.add_one_mul]
    have hdef := finrank_range_one_sub_mul_le P L.prod
    rw [range_one_sub_eq_ker_of_idempotent P hP] at hdef
    omega

/-- No restriction on the ranks of the idempotent factors is needed for the lower bound. -/
private theorem finrank_range_one_sub_le_length_mul_finrank_ker (A : End K V) (L : List (End K V))
    (hL : L.prod = A) (h : ∀ P ∈ L, P * P = P) :
    finrank K (1 - A).range ≤ L.length * finrank K A.ker := by
  rw [← hL]
  apply finrank_range_one_sub_list_prod_le
  intro P hp
  refine ⟨h P hp, ?_⟩
  have h₁ := P.finrank_range_add_finrank_ker
  have h₂ := L.prod.finrank_range_add_finrank_ker
  have h₃ := finrank_range_prod_le_of_mem L hp
  omega

/-- The length-one rank inequality already forces idempotence. -/
private theorem idempotent_of_finrank_range_one_sub_le_finrank_ker (A : End K V)
    (h : finrank K (1 - A).range ≤ finrank K A.ker) : A * A = A := by
  have heq := Submodule.eq_of_le_of_finrank_le (ker_le_range_one_sub A) h
  ext x
  have hx : (1 - A) x ∈ A.ker := heq.ge ⟨x, rfl⟩
  change A (x - A x) = 0 at hx
  exact (sub_eq_zero.mp ((map_sub A x (A x)) ▸ hx)).symm

end Module.End

namespace Module.End
open LinearMap
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private theorem exists_idempotent_list_of_le (m : ℕ) (A : End K V)
    (h : finrank K (range (1 - A)) ≤ (m + 1) * finrank K (ker A)) :
    ∃ L : List (End K V), L.length = m + 1 ∧ L.prod = A ∧
      ∀ P ∈ L, P * P = P ∧ finrank K (range P) = finrank K (range A) := by
  induction m generalizing A with
  | zero =>
    have hA := idempotent_of_finrank_range_one_sub_le_finrank_ker A (by simpa using h)
    exact ⟨[A], rfl, by simp, by simpa using And.intro hA (rfl : finrank K A.range = _)⟩
  | succ m ih =>
    obtain ⟨D, hdKer, hdRan, hg⟩ := exists_growth_subspace A
    obtain ⟨P, B, hP, hPU, hPB, hK, hD⟩ := projection_factorization_step A D hdKer hdRan
    have hB := B.finrank_range_add_finrank_ker
    rw [hK] at hB
    have hr : finrank K B.range = finrank K A.range := by
      have := A.finrank_range_add_finrank_ker
      omega
    have hnext : finrank K (range (1 - B)) ≤ (m + 1) * finrank K (ker B) := by
      rw [hK]
      have hA := A.finrank_range_add_finrank_ker
      have ha := (1 - A).finrank_range_add_finrank_ker
      have hb := (1 - B).finrank_range_add_finrank_ker
      have hmono := Submodule.finrank_mono hD
      have hd : finrank K (ker A) ≤ (m + 1) * finrank K (ker A) := by
        rw [Nat.add_one_mul]; omega
      rw [Nat.add_one_mul] at h
      omega
    obtain ⟨L, hl, he, hL⟩ := ih B hnext
    refine ⟨P :: L, by simp [hl], by rw [List.prod_cons, he, hPB], ?_⟩
    intro Q hQ
    rcases List.mem_cons.mp hQ with rfl | hQ
    · exact ⟨hP, by rw [hPU]⟩
    · exact ⟨(hL Q hQ).1, (hL Q hQ).2.trans hr⟩

/-- **Exact length of a product of idempotents of prescribed rank.**
Let $A$ be an endomorphism of a finite-dimensional vector space over a field, and let $k$ be a
positive integer. Then $A$ is a product of exactly $k$ idempotents, each of rank equal to that
of $A$, if and only if $\operatorname{rank}(I-A)\le k\dim\ker A$.

Source: G. M. S. Gomes and J. M. Howie, *Idempotent endomorphisms of an independence algebra of
finite rank*, Proc. Edinburgh Math. Soc. 38 (1995), no. 1, 107–116,
[abstract, p. 107](https://doi.org/10.1017/S0013091500006234), attribute the singular-matrix
criterion to Ballantine. Their abstract does not specify the field or prescribe the ranks of the
factors. The construction over any field with all factor ranks equal to the rank of $A$, and
the formulation including invertible endomorphisms, are proved here. -/
public theorem exists_idempotent_product_iff_rank_sub_le (A : End K V) {k : ℕ} (hk : 0 < k) :
    (∃ L : List (End K V), L.length = k ∧ L.prod = A ∧ ∀ P ∈ L,
      P * P = P ∧ finrank K (range P) = finrank K (range A)) ↔
        finrank K (range (1 - A)) ≤ k * finrank K (ker A) := by
  constructor
  · rintro ⟨L, rfl, hA, hL⟩
    exact finrank_range_one_sub_le_length_mul_finrank_ker A L hA (fun P hp => (hL P hp).1)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact exists_idempotent_list_of_le m A

/-- **Least idempotent factor count of a singular endomorphism.**
For a singular endomorphism $A$ of a finite-dimensional vector space over any field, the least
positive number of idempotents whose product is $A$ equals
$\lceil\operatorname{rank}(I-A)/\dim\ker A\rceil$. This lower bound holds without prescribing
the ranks of the factors. There is a minimizing product in which every factor has the rank of $A$.

Source: G. M. S. Gomes and J. M. Howie, *Idempotent endomorphisms of an independence algebra of
finite rank*, Proc. Edinburgh Math. Soc. 38 (1995), no. 1, 107–116,
[abstract, p. 107](https://doi.org/10.1017/S0013091500006234), state the singular-matrix
inequality for idempotent factors of unspecified ranks, attributing it to Ballantine.
The ceiling minimum with an equal-rank minimizing product over any field is derived here. -/
public theorem isLeast_idempotent_product_length (A : End K V) (hA : ¬ IsUnit A) :
    let c := finrank K (range (1 - A)) ⌈/⌉ finrank K (ker A)
    IsLeast {k : ℕ | 0 < k ∧ ∃ L : List (End K V), L.length = k ∧ L.prod = A ∧
      ∀ P ∈ L, P * P = P} c ∧ ∃ L : List (End K V), L.length = c ∧ L.prod = A ∧
      ∀ P ∈ L, P * P = P ∧ finrank K (range P) = finrank K (range A) := by
  have hd : 0 < finrank K A.ker := Nat.pos_of_ne_zero fun hz =>
    hA (A.isUnit_iff_ker_eq_bot.mpr (Submodule.finrank_eq_zero.mp hz))
  have hs := Submodule.finrank_mono (ker_le_range_one_sub A)
  let c := finrank K (range (1 - A)) ⌈/⌉ finrank K (ker A)
  have hle (k : ℕ) : c ≤ k ↔ finrank K (range (1 - A)) ≤ k * finrank K A.ker := by
    rw [Nat.mul_comm k]; exact ceilDiv_le_iff_le_mul hd
  have hc : 0 < c := by
    by_contra! h
    have := (hle 0).mp h
    simp only [Nat.zero_mul] at this
    omega
  obtain ⟨L, hlen, hprod, hf⟩ :=
    (A.exists_idempotent_product_iff_rank_sub_le hc).mpr ((hle c).mp le_rfl)
  refine ⟨⟨⟨hc, L, hlen, hprod, fun P hp => (hf P hp).1⟩, ?_⟩, L, hlen, hprod, hf⟩
  rintro k ⟨_, M, rfl, hM, hi⟩
  exact (hle _).mpr (finrank_range_one_sub_le_length_mul_finrank_ker A M hM hi)

end Module.End
