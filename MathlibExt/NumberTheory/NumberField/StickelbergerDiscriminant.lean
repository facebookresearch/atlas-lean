/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-!
# Stickelberger's theorem on the discriminant of a number field

The discriminant $d_K$ of a number field $K$ is congruent to $0$ or $1$ modulo $4$
(`NumberField.discr_emod_four_eq_zero_or_one`).

The proof is the classical one. Let $(\alpha_j)$ be an integral basis and $(\sigma_i)$ the
embeddings of $K$ into an algebraic closure $\overline{\mathbb{Q}}$, so that
$d_K = \det(\sigma_i(\alpha_j))^2$. Split the Leibniz expansion of the determinant as $P - N$,
where $P$ collects the terms of the even permutations and $N$ those of the odd ones. Every
automorphism of $\overline{\mathbb{Q}}$ permutes the embeddings, hence either fixes $P$ and $N$ or
exchanges them; so $P + N$ and $PN$ are rational algebraic integers, that is integers, and
$d_K = (P + N)^2 - 4PN \equiv (P + N)^2 \equiv 0, 1 \pmod 4$.

## References

* J. S. Milne, *Algebraic Number Theory*, version 3.08 (2020), available at
  <https://www.jmilne.org/math/CourseNotes/ANT.pdf>, Proposition 2.40(b) (Stickelberger's
  theorem), p. 39.
-/

public section

open Equiv Finset Matrix

namespace NumberField

section SignedPart

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The sum of the terms of the Leibniz expansion of `det M` over the permutations of sign `s`,
each term taken without its sign. -/
private noncomputable def signedPart (s : ℤˣ) (M : Matrix n n R) : R :=
  ∑ σ ∈ univ.filter (fun σ : Perm n => Perm.sign σ = s), ∏ i, M (σ i) i

private theorem det_eq_signedPart_sub_signedPart (M : Matrix n n R) :
    M.det = signedPart 1 M - signedPart (-1) M := by
  rw [det_apply, signedPart, signedPart,
    ← sum_filter_add_sum_filter_not univ (fun σ : Perm n => Perm.sign σ = 1)]
  have hfilter : univ.filter (fun σ : Perm n => ¬ Perm.sign σ = 1) =
      univ.filter (fun σ : Perm n => Perm.sign σ = -1) := by
    ext σ
    simp [Int.units_ne_iff_eq_neg]
  rw [hfilter, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · exact sum_congr rfl fun σ hσ => by rw [(mem_filter.mp hσ).2, one_smul]
  · exact sum_congr rfl fun σ hσ => by rw [(mem_filter.mp hσ).2, Units.neg_smul, one_smul]

private theorem signedPart_submatrix (s : ℤˣ) (M : Matrix n n R) (π : Perm n) :
    signedPart s (M.submatrix id π) = signedPart (Perm.sign π * s) M := by
  unfold signedPart
  refine sum_equiv (Equiv.mulRight π⁻¹) (fun σ => ?_) (fun σ _ => ?_)
  · simp only [mem_filter, mem_univ, true_and, coe_mulRight, Perm.sign_mul, Perm.sign_inv]
    rw [mul_comm (Perm.sign π) s]
    exact (mul_left_inj _).symm
  · simp only [submatrix_apply, id, coe_mulRight]
    exact Fintype.prod_equiv π _ _ fun k => by simp

private theorem map_signedPart {S : Type*} [CommRing S] (f : R →+* S) (s : ℤˣ)
    (M : Matrix n n R) : f (signedPart s M) = signedPart s (M.map f) := by
  simp [signedPart, map_sum, map_prod]

end SignedPart

/-- **Stickelberger's theorem.** The discriminant $d_K$ of a number field $K$ satisfies
$d_K \equiv 0$ or $d_K \equiv 1 \pmod 4$; here $d_K \bmod 4$ is the remainder in
$\{0, 1, 2, 3\}$.

Source: J. S. Milne, *Algebraic Number Theory*, version 3.08 (2020), Proposition 2.40(b),
p. 39. -/
theorem discr_emod_four_eq_zero_or_one (K : Type*) [Field K] [NumberField K] :
    discr K % 4 = 0 ∨ discr K % 4 = 1 := by
  classical
  let E := AlgebraicClosure ℚ
  let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  have hcard : Fintype.card ι = Fintype.card (K →ₐ[ℚ] E) := by
    rw [AlgHom.card ℚ K E, ← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank]
  let e : ι ≃ (K →ₐ[ℚ] E) := Fintype.equivOfCardEq hcard
  let M := Algebra.embeddingsMatrixReindex ℚ E (integralBasis K) e
  have hM : ∀ i j, M i j = e j (integralBasis K i) := fun i j => by
    simp [M, Algebra.embeddingsMatrixReindex]
  set P := signedPart 1 M with hP
  set N := signedPart (-1) M with hN
  -- The entries of `M`, hence `P` and `N`, are algebraic integers.
  have hint : ∀ s : ℤˣ, signedPart s M ∈ integralClosure ℤ E := fun s =>
    Subalgebra.sum_mem _ fun σ _ => Subalgebra.prod_mem _ fun i _ => by
      rw [_root_.mem_integralClosure_iff, hM, integralBasis_apply]
      exact (RingOfIntegers.isIntegral_coe _).map ((e i).restrictScalars ℤ)
  -- Every automorphism of `E` fixes `P + N` and `P * N`.
  have hfix : ∀ τ : Gal(E/ℚ), τ (P + N) = P + N ∧ τ (P * N) = P * N := by
    intro τ
    let c : (K →ₐ[ℚ] E) ≃ (K →ₐ[ℚ] E) :=
      { toFun := fun σ => (τ : E →ₐ[ℚ] E).comp σ
        invFun := fun σ => (τ.symm : E →ₐ[ℚ] E).comp σ
        left_inv := fun σ => by ext; simp
        right_inv := fun σ => by ext; simp }
    let π : Perm ι := (e.trans c).trans e.symm
    have hmap : M.map (τ : E →+* E) = M.submatrix id π := by
      ext i j
      simp [hM, π, c]
    have hτ : ∀ s : ℤˣ, τ (signedPart s M) = signedPart (Perm.sign π * s) M := fun s => by
      rw [← signedPart_submatrix, ← hmap]
      exact map_signedPart (τ : E →+* E) s M
    rw [map_add, map_mul, hτ, hτ]
    rcases Int.units_eq_one_or (Perm.sign π) with h | h <;> rw [h]
    · simp [P, N]
    · simp [P, N, add_comm, mul_comm]
  -- Hence `P + N` and `P * N` are rational integers.
  have hZ : ∀ x : E, x ∈ integralClosure ℤ E → (∀ τ : Gal(E/ℚ), τ x = x) →
      ∃ a : ℤ, (a : E) = x := by
    intro x hx hxτ
    obtain ⟨q, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr hxτ
    have hq : IsIntegral ℤ q := by
      rw [← isIntegral_algHom_iff ((Algebra.ofId ℚ E).restrictScalars ℤ)
        (algebraMap ℚ E).injective]
      exact hx
    obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
    exact ⟨a, by simp⟩
  obtain ⟨a, ha⟩ := hZ (P + N) (Subalgebra.add_mem _ (hint 1) (hint (-1)))
    fun τ => (hfix τ).1
  obtain ⟨c, hc⟩ := hZ (P * N) (Subalgebra.mul_mem _ (hint 1) (hint (-1)))
    fun τ => (hfix τ).2
  -- `d_K = (P - N) ^ 2 = (P + N) ^ 2 - 4 P N`.
  have key : discr K = a ^ 2 - 4 * c := by
    have h1 := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ E (integralBasis K) e
    rw [← coe_discr, det_eq_signedPart_sub_signedPart, map_intCast] at h1
    have h2 : ((discr K : ℤ) : E) = ((a ^ 2 - 4 * c : ℤ) : E) := by
      rw [h1]
      push_cast
      rw [ha, hc]
      ring
    exact_mod_cast h2
  rw [key]
  have := Int.sq_emod_four a
  omega

end NumberField
