/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SubspaceCount
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Gaussian binomial moments of matrix codes

Double counting pairs consisting of a codeword and a subspace of its kernel relates the rank
moments of a matrix space over a finite field to those of its entrywise-dot dual.
-/

namespace Matrix

open Finset Module Submodule MathlibExt

namespace RankMoment

private abbrev Mat (K : Type*) (m n : ℕ) := Matrix (Fin m) (Fin n) K
private abbrev V (K : Type*) (n : ℕ) := Fin n → K

variable {K : Type*} [Field K] {m n : ℕ}

private def pairing (K : Type*) [Field K] (m n : ℕ) : LinearMap.BilinForm K (Mat K m n) :=
  LinearMap.mk₂ K (fun A B => ∑ i, A i ⬝ᵥ B i)
    (by intro x y z; change ∑ i, (x i + y i) ⬝ᵥ z i = _; simp [add_dotProduct, sum_add_distrib])
    (by intro a x y; change ∑ i, (a • x i) ⬝ᵥ y i = _; simp [smul_dotProduct, mul_sum, smul_eq_mul])
    (by intro x y z; change ∑ i, x i ⬝ᵥ (y i + z i) = _; simp [dotProduct_add, sum_add_distrib])
    (by intro a x y; change ∑ i, x i ⬝ᵥ (a • y i) = _; simp [dotProduct_smul, mul_sum, smul_eq_mul])

private abbrev perp (U : Submodule K (V K n)) :=
  LinearMap.BilinForm.orthogonal (dotProductBilin K K) U

private theorem dot_nd : (dotProductBilin K K : LinearMap.BilinForm K (V K n)).Nondegenerate := by
  constructor
  · intro x hx; ext i; simpa [dotProductBilin] using hx (Pi.single i 1)
  · intro x hx; ext i; simpa [dotProductBilin] using hx (Pi.single i 1)

private theorem perp_dim (U : Submodule K (V K n)) : finrank K (perp U) = n - finrank K U := by
  simpa using LinearMap.BilinForm.finrank_orthogonal dot_nd U

private theorem perp_perp (U : Submodule K (V K n)) : perp (perp U) = U := by
  apply LinearMap.BilinForm.orthogonal_orthogonal dot_nd; intro x y h
  exact (dotProduct_comm y x).trans h

private theorem pair_nd : (pairing K m n).Nondegenerate := by
  constructor
  · intro A h; ext i j
    have hs := h (Matrix.single i j 1)
    simpa [pairing, Matrix.single, dotProduct, mul_ite, ite_and] using hs
  · intro A h; ext i j
    have hs := h (Matrix.single i j 1)
    simpa [pairing, Matrix.single, dotProduct, ite_mul, ite_and] using hs

end RankMoment

/-- **Entrywise dual of a matrix code.** For a linear space $C$ of $m$ by $n$ matrices over
$K$, its dual consists of the matrices $B$ such that $\sum_{i,j}A_{ij}B_{ij}=0$ for all
$A\in C$. This is the pairing $\operatorname{tr}(AB^T)$, with no field conjugation. -/
public def rankCodeDual {K : Type*} [Field K] {m n : ℕ}
    (C : Submodule K (Matrix (Fin m) (Fin n) K)) : Submodule K (Matrix (Fin m) (Fin n) K) :=
  (RankMoment.pairing K m n).orthogonal C

namespace RankMoment

variable {K : Type*} [Field K] {m n : ℕ}

private def rows (m : ℕ) (U : Submodule K (V K n)) : Submodule K (Mat K m n) where
  carrier := {A | ∀ i, A i ∈ U}
  zero_mem' := fun _ => U.zero_mem
  add_mem' hx hy i := U.add_mem (hx i) (hy i)
  smul_mem' c _ hx i := U.smul_mem c (hx i)

private theorem row_dim (m : ℕ) (U : Submodule K (V K n)) :
    finrank K (rows m U) = m * finrank K U := by
  let e : rows m U ≃ₗ[K] (Fin m → U) := {
    toFun := fun A i => ⟨A.val i, A.property i⟩
    invFun := fun f => ⟨of (fun i => (f i).val), fun i => (f i).property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, finrank_pi_fintype]; simp

private theorem row_dual (m : ℕ) (U : Submodule K (V K n)) :
    rankCodeDual (rows m U) = rows m (perp U) := by
  apply Eq.symm; apply eq_of_le_of_finrank_le
  · intro B h A hA; change ∑ i, A i ⬝ᵥ B i = 0; apply Finset.sum_eq_zero
    intro i _; exact h i (A i) (hA i)
  · rw [rankCodeDual, LinearMap.BilinForm.finrank_orthogonal pair_nd, row_dim, row_dim, perp_dim]
    simp [Module.finrank_matrix, Nat.mul_sub]

private theorem dual_sup (C D : Submodule K (Mat K m n)) :
    rankCodeDual (C ⊔ D) = rankCodeDual C ⊓ rankCodeDual D := by
  ext B; constructor
  · intro h; exact ⟨fun A hA => h A ((le_sup_left : C ≤ C ⊔ D) hA),
      fun A hA => h A ((le_sup_right : D ≤ C ⊔ D) hA)⟩
  · rintro ⟨hC, hD⟩ A hA; obtain ⟨X, hX, Y, hY, rfl⟩ := Submodule.mem_sup.mp hA
    change pairing K m n (X + Y) B = 0
    rw [map_add, LinearMap.add_apply, hC X hX, hD Y hY, add_zero]

private abbrev Plane (K : Type*) [Field K] (n k : ℕ) :=
  {U : Submodule K (V K n) // finrank K U = k}

private noncomputable def complement (K : Type*) [Field K] {n k : ℕ} (hk : k ≤ n) :
    Plane K n k ≃ Plane K n (n - k) where
  toFun U := ⟨perp U.val, by rw [perp_dim, U.property]⟩
  invFun U := ⟨perp U.val, by rw [perp_dim, U.property]; omega⟩
  left_inv U := Subtype.ext (perp_perp U.val)
  right_inv U := Subtype.ext (perp_perp U.val)

section

variable [Finite K]

private theorem card_pow (W : Type*) [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    Nat.card W = Nat.card K ^ finrank K W := by
  classical
  let := Fintype.ofFinite K
  have : Finite W := Module.finite_of_finite K
  let := Fintype.ofFinite W
  simpa only [Nat.card_eq_fintype_card] using Module.card_eq_pow_finrank (K := K) (V := W)

private theorem local_count (C : Submodule K (Mat K m n)) (U : Submodule K (V K n)) :
    Nat.card K ^ (m * finrank K U) * Nat.card (C ⊓ rows m (perp U) : Submodule K _) =
      Nat.card C * Nat.card (rankCodeDual C ⊓ rows m U : Submodule K _) := by
  let D := rows m (perp U)
  have hD : rankCodeDual D = rows m U := by dsimp only [D]; rw [row_dual, perp_perp]
  have h := Submodule.finrank_sup_add_finrank_inf_eq C D
  have hle := (C ⊔ D).finrank_le
  have hdual : finrank K (rankCodeDual (C ⊔ D)) = m * n - finrank K ↥(C ⊔ D) := by
    rw [rankCodeDual, LinearMap.BilinForm.finrank_orthogonal pair_nd]; simp [Module.finrank_matrix]
  have hsum : finrank K D + m * finrank K U = m * n := by
    dsimp only [D]; rw [row_dim, perp_dim, ← Nat.mul_add]; congr 1
    have := U.finrank_le; simp at this; omega
  change finrank K ↥(C ⊔ D) ≤ finrank K (Matrix (Fin m) (Fin n) K) at hle
  simp [Module.finrank_matrix] at hle
  rw [dual_sup, hD] at hdual
  rw [card_pow (K := K) (C ⊓ D : Submodule K _), card_pow (K := K) C,
    card_pow (K := K) (rankCodeDual C ⊓ rows m U : Submodule K _), ← pow_add, ← pow_add]
  congr 1; omega

private abbrev rowSpace (A : Mat K m n) := Submodule.span K (Set.range A.row)

omit [Finite K] in
private theorem in_row_constraint (A : Mat K m n) (U : Submodule K (V K n)) :
    A ∈ rows m (perp U) ↔ U ≤ perp (rowSpace A) := by
  have h : A ∈ rows m (perp U) ↔ rowSpace A ≤ perp U := by
    rw [rowSpace, Submodule.span_le]; exact Set.range_subset_iff.symm
  rw [h]; constructor
  · intro h; exact (perp_perp U) ▸ (LinearMap.BilinForm.orthogonal_le (B := dotProductBilin K K) h)
  · intro h; exact (perp_perp (rowSpace A)) ▸
      (LinearMap.BilinForm.orthogonal_le (B := dotProductBilin K K) h)

private theorem planes_below (T : Submodule K (V K n)) (k : ℕ) :
    Nat.card {U : Plane K n k // U.val ≤ T} = gaussBinom (Nat.card K) (finrank K T) k := by
  let e : {U : Plane K n k // U.val ≤ T} ≃ {S : Submodule K T // finrank K S = k} := {
    toFun := fun ⟨⟨U, hU⟩, h⟩ =>
      ⟨U.submoduleOf T, (Submodule.submoduleOfEquivOfLe h).finrank_eq.trans hU⟩
    invFun := fun ⟨S, hS⟩ => ⟨⟨S.map T.subtype, (T.equivSubtypeMap S).finrank_eq.symm.trans hS⟩,
      T.map_subtype_le S⟩
    left_inv := fun ⟨⟨U, hU⟩, h⟩ => Subtype.ext (Subtype.ext (by
      change (U.comap T.subtype).map T.subtype = U
      rw [Submodule.map_comap_eq, T.range_subtype, inf_eq_right.mpr h]))
    right_inv := fun ⟨S, hS⟩ => Subtype.ext (by
      change (S.map T.subtype).comap T.subtype = S
      exact Submodule.comap_map_eq_of_injective T.subtype_injective _) }
  rw [Nat.card_congr e, Submodule.card_submodule_finrank_eq_gaussBinom]

end

open scoped Classical in
private theorem total [Fintype K] (C : Submodule K (Mat K m n)) (k : ℕ) :
    ∑ A : C, gaussBinom (Nat.card K) (n - A.val.rank) k =
      ∑ U : Plane K n k, Nat.card (C ⊓ rows m (perp U.val) : Submodule K _) := by
  classical
  let I (A : C) (U : Plane K n k) : Prop := A.val ∈ rows m (perp U.val)
  have col (A : C) : gaussBinom (Nat.card K) (n - A.val.rank) k =
      ∑ U : Plane K n k, if I A U then 1 else 0 := by
    simp only [I, in_row_constraint, sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    rw [planes_below, perp_dim, A.val.rank_eq_finrank_span_row]; rfl
  have row (U : Plane K n k) : Nat.card (C ⊓ rows m (perp U.val) : Submodule K _) =
      ∑ A : C, if I A U then 1 else 0 := by
    simp only [sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr {
      toFun := fun A => ⟨⟨A.val, A.property.1⟩, A.property.2⟩
      invFun := fun A => ⟨A.val.val, A.val.property, A.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simp_rw [col, row]; exact sum_comm

private theorem gauss_compl (K : Type*) [Field K] [Finite K] {n k : ℕ} (hk : k ≤ n) :
    gaussBinom (Nat.card K) n (n - k) = gaussBinom (Nat.card K) n k := by
  have h := Nat.card_congr (complement K hk).symm
  simpa only [Plane, Submodule.card_submodule_finrank_eq_gaussBinom, Module.finrank_pi,
    Fintype.card_fin] using h

end RankMoment

open RankMoment

/-- **Membership in the entrywise dual.** A matrix $B$ belongs to the dual of a matrix code
$C$ exactly when $\sum_{i,j} A_{ij} B_{ij}=0$ for every $A\in C$. -/
public theorem mem_rankCodeDual_iff {K : Type*} [Field K] {m n : ℕ}
    (C : Submodule K (Matrix (Fin m) (Fin n) K)) (B : Matrix (Fin m) (Fin n) K) :
    B ∈ rankCodeDual C ↔ ∀ A ∈ C, ∑ i, ∑ j, A i j * B i j = 0 := Iff.rfl

open scoped Classical in
/-- **Binomial moment duality for matrix codes.** Let $C$ be any linear subspace of $m$ by
$n$ matrices over a field of order $q$ and $C^\perp$ its dual for the entrywise dot product.
For $0\le k\le n$, the sum over $A\in C$ of the Gaussian coefficients
$\binom{n-\operatorname{rank}A}{k}_q$, multiplied by $q^{mk}$, equals $|C|$ times the sum
over $B\in C^\perp$ of $\binom{n-\operatorname{rank}B}{n-k}_q$. At $k=0$ both sides are
$|C|$; at $k=n$ this gives $q^{mn}=|C|\,|C^\perp|$.

Source: M. Gadouleau and Z. Yan, *MacWilliams Identity for Codes with the Rank Metric*,
EURASIP Journal on Wireless Communications and Networking 2008, Article 754021,
[DOI](https://doi.org/10.1155/2008/754021), read in
[arXiv:0706.1751v3](https://arxiv.org/pdf/0706.1751v3#page=10), Proposition 4, (21), p. 10,
for extension-field-linear vector codes. The version for every base-field-linear matrix code
with the entrywise dual is derived here. -/
public theorem rankCode_binomialMoment_duality {K : Type*} [Field K] [Fintype K] {m n : ℕ}
    (C : Submodule K (Matrix (Fin m) (Fin n) K)) (k : ℕ) (hk : k ≤ n) :
    Nat.card K ^ (m * k) * (∑ A : C, gaussBinom (Nat.card K) (n - A.val.rank) k) =
      Nat.card C * ∑ B : rankCodeDual C, gaussBinom (Nat.card K) (n - B.val.rank) (n - k) := by
  classical
  rw [total C k, total (rankCodeDual C) (n - k)]
  rw [Finset.mul_sum, Finset.mul_sum]
  let e := complement K hk
  conv_rhs => rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl; intro U _
  change _ = Nat.card C * Nat.card (rankCodeDual C ⊓ rows m (perp (perp U.val)) : Submodule K _)
  rw [perp_perp]; simpa only [U.property] using local_count C U.val

open scoped Classical in
/-- **Rank moments below the first nonzero dual rank.** Suppose every nonzero matrix in the
entrywise dual of a linear code $C$ of $m$ by $n$ matrices over $\mathbb F_q$ has rank greater
than $k$, where $0\le k\le n$. Then $q^{mk}$ times the sum over $A\in C$ of
$\binom{n-\operatorname{rank}A}{k}_q$ is exactly $|C|\binom{n}{k}_q$. The hypothesis is vacuous
when the dual is zero.

Source: M. Gadouleau and Z. Yan, *MacWilliams Identity for Codes with the Rank Metric*,
EURASIP Journal on Wireless Communications and Networking 2008, Article 754021,
[DOI](https://doi.org/10.1155/2008/754021), read in
[arXiv:0706.1751v3](https://arxiv.org/pdf/0706.1751v3#page=10), Corollary 2, (23), p. 10,
for extension-field-linear vector codes. The arbitrary matrix-code formulation is derived here. -/
public theorem rankCode_binomialMoment_of_dual_rank_gt {K : Type*} [Field K] [Fintype K] {m n : ℕ}
    (C : Submodule K (Matrix (Fin m) (Fin n) K)) (k : ℕ) (hk : k ≤ n)
    (h : ∀ B ∈ rankCodeDual C, B ≠ 0 → k < B.rank) :
    Nat.card K ^ (m * k) * (∑ A : C, gaussBinom (Nat.card K) (n - A.val.rank) k) =
      Nat.card C * gaussBinom (Nat.card K) n k := by
  classical
  rw [rankCode_binomialMoment_duality C k hk, Finset.sum_eq_single (0 : rankCodeDual C)]
  · simp only [Submodule.coe_zero, Matrix.rank_zero, Nat.sub_zero, gauss_compl K hk]
  · intro B _ hB; apply gaussBinom_eq_zero_of_lt
    have h₁ := h B B.property (fun e => hB (Subtype.ext e))
    have h₂ := B.val.rank_le_card_width; rw [Fintype.card_fin] at h₂; omega
  · simp

end Matrix
