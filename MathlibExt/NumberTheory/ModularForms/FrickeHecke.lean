/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.FrickeCuspForm
public import MathlibExt.NumberTheory.ModularForms.HeckeTpGamma0
import Mathlib.GroupTheory.DoubleCoset

/-!
# The Fricke involution commutes with `T_p` away from the level

For `N ≥ 1`, a prime `p ∤ N` and a cusp form `f ∈ S₂(Γ₀(N))`,
`CuspForm.fricke_heckeTLin` states `(T_p f) ∣[2] W_N = T_p (f ∣[2] W_N)`, where
`W_N = ModularForm.frickeGL N = !![0, -1; N, 0]`, `f ↦ f ∣[2] W_N` is `CuspForm.fricke N 2` and
`T_p` is `CuspForm.heckeTLin 2`.

The proof conjugates the double coset `Γ₀(N) diag(1, p) Γ₀(N)` by `W_N`: as `W_N` normalises
`Γ₀(N)` (`ModularForm.toConjAct_frickeGL_inv_smul`) and `W_N diag(1, p) W_N⁻¹ = diag(p, 1)`, which
lies in that double coset, the conjugates `W_N a W_N⁻¹` of the representatives `a` of
`CuspForm.heckeCosetReps p` again split it into disjoint right cosets. So `T_p` is also the sum of
the `f ∣[2] W_N a W_N⁻¹` (`CuspForm.coe_doubleCosetMap_eq_sum`,
`CuspForm.doubleCosetMap_diag_eq_heckeTLin`), and slashing by `W_N` gives the sum of the
`f ∣[2] W_N a`, which is `T_p (f ∣[2] W_N)`.

## References

* J. E. Cremona, *Algorithms for Modular Elliptic Curves*, 2nd ed., Cambridge University Press,
  1997; online edition (https://johncremona.github.io/book/fulltext/chapter2.pdf), by the page
  numbers printed there: Chapter II, §2.4, pp. 18–19. On `S₂(N) = S₂(Γ₀(N))`, with
  `(f ∣ M)(z) = (ad - bc)(cz + d)⁻² f(Mz)` (p. 18), the product of the `W_q`, `q ∣ N`, is the
  Fricke involution `W_N` with matrix `!![0, -1; N, 0]`, and (p. 19) "The operators `T_p` for
  primes `p` not dividing `N` and `W_q` for primes `q` dividing `N` together generate a
  commutative ℚ-algebra".
* H. Darmon, *Rational points on modular elliptic curves*, CBMS Regional Conference Series in
  Mathematics 101, American Mathematical Society, 2004; author's version
  (https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf), by the page
  numbers printed there: (2.12), p. 17, the involution `w_N` of `S₂^new(N)` from
  `τ ↦ -1/(Nτ)`, and p. 18, where it "commutes with the Hecke operators in `T₀`", before (2.13).
* W. A. Stein, *Modular Forms: A Computational Approach*, Graduate Studies in Mathematics 79,
  American Mathematical Society, 2007; author's version
  (https://wstein.org/books/modform/stein-modform.pdf), §10.5, p. 183: the Atkin–Lehner
  involution `W_N(f) = N^((2-k)/2) f ∣[w_N]_k` with `w_N = !![0, -1; N, 0]`, which acts on
  `S_k(Γ₀(N))`; in weight `2` it is `f ↦ f ∣[2] W_N`.
-/

@[expose] public section

open Matrix CongruenceSubgroup ModularForm
open scoped MatrixGroups Pointwise

namespace CuspForm

variable {N p : ℕ} [NeZero N]

/- `W_N x W_N⁻¹ ∈ Γ₀(N)` if and only if `x ∈ Γ₀(N)`, in `GL(2, ℝ)`. -/
private theorem frickeGL_mul_mul_inv_mem_iff (x : GL (Fin 2) ℝ) :
    frickeGL N * x * (frickeGL N)⁻¹ ∈ (Gamma0 N).map (SpecialLinearGroup.mapGL ℝ) ↔
      x ∈ (Gamma0 N).map (SpecialLinearGroup.mapGL ℝ) := by
  have h := SetLike.ext_iff.1 (toConjAct_frickeGL_inv_smul N) x
  rwa [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv,
    ConjAct.toConjAct_smul] at h

/- Conjugation by `W_N` maps `Γ₀(N)` onto itself. -/
private theorem image_conj_frickeGL :
    ⇑(MulAut.conj (frickeGL N)) ''
        (((Gamma0 N).map (SpecialLinearGroup.mapGL ℝ) : Subgroup _) : Set (GL (Fin 2) ℝ)) =
      (((Gamma0 N).map (SpecialLinearGroup.mapGL ℝ) : Subgroup _) : Set (GL (Fin 2) ℝ)) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [MulAut.conj_apply]
    exact (frickeGL_mul_mul_inv_mem_iff x).2 hx
  · intro hy
    refine ⟨(frickeGL N)⁻¹ * y * frickeGL N, ?_, ?_⟩
    · have e : frickeGL N * ((frickeGL N)⁻¹ * y * frickeGL N) * (frickeGL N)⁻¹ = y := by group
      rw [SetLike.mem_coe, ← frickeGL_mul_mul_inv_mem_iff, e]
      exact hy
    · rw [MulAut.conj_apply]
      group

/- `W_N diag(1, p) W_N⁻¹ = diag(p, 1)`. -/
private theorem frickeGL_mul_diag_mul_inv (hp : p.Prime) :
    frickeGL N * GeneralLinearGroup.map (Rat.castHom ℝ) (intMatrixToGL _ (det_diag_ne_zero hp)) *
        (frickeGL N)⁻¹ = heckeDiagMatrix p := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, val_frickeGL, val_heckeDiagMatrix hp.ne_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [intMatrixToGL, Matrix.mul_apply, Fin.sum_univ_two]

/- `Γ₀(N) diag(1, p) Γ₀(N)` is the union of the right cosets `Γ₀(N) W_N a W_N⁻¹`,
`a ∈ heckeCosetReps p`. -/
private theorem doubleCoset_diag_eq_iUnion_frickeGL (hp : p.Prime) (hpN : ¬ p ∣ N) :
    (((Gamma0 N).map (SpecialLinearGroup.mapGL ℝ) : Subgroup _) : Set (GL (Fin 2) ℝ)) *
        {GeneralLinearGroup.map (Rat.castHom ℝ) (intMatrixToGL _ (det_diag_ne_zero hp))} *
        (((Gamma0 N).map (SpecialLinearGroup.mapGL ℝ) : Subgroup _) : Set (GL (Fin 2) ℝ)) =
      ⋃ a ∈ heckeCosetReps p,
        (((Gamma0 N).map (SpecialLinearGroup.mapGL ℝ) : Subgroup _) : Set (GL (Fin 2) ℝ)) *
          {frickeGL N * a * (frickeGL N)⁻¹} := by
  have hD : heckeDiagMatrix p ∈
      (((Gamma0 N).map (SpecialLinearGroup.mapGL ℝ) : Subgroup _) : Set (GL (Fin 2) ℝ)) *
        {GeneralLinearGroup.map (Rat.castHom ℝ) (intMatrixToGL _ (det_diag_ne_zero hp))} *
        (((Gamma0 N).map (SpecialLinearGroup.mapGL ℝ) : Subgroup _) : Set (GL (Fin 2) ℝ)) := by
    rw [doubleCoset_diag_eq_iUnion hp hpN]
    exact Set.mem_biUnion (Finset.mem_insert_self _ _)
      ⟨1, Subgroup.one_mem _, _, rfl, one_mul _⟩
  have hDD := DoubleCoset.doubleCoset_eq_of_mem hD
  have himg := congrArg (⇑(MulAut.conj (frickeGL N)) '' ·) (doubleCoset_diag_eq_iUnion hp hpN)
  simp only [Set.image_mul, Set.image_singleton, Set.image_iUnion₂, image_conj_frickeGL,
    MulAut.conj_apply, frickeGL_mul_diag_mul_inv hp] at himg
  exact hDD.symm.trans himg

/- The right cosets `Γ₀(N) W_N a W_N⁻¹`, `a ∈ heckeCosetReps p`, are pairwise disjoint. -/
private theorem frickeGL_conj_disjoint (hp : p.Prime) {a a' : GL (Fin 2) ℝ}
    (ha : a ∈ heckeCosetReps p) (ha' : a' ∈ heckeCosetReps p)
    (h : (((((Gamma0 N).map (SpecialLinearGroup.mapGL ℝ) : Subgroup _) : Set (GL (Fin 2) ℝ)) *
      {frickeGL N * a * (frickeGL N)⁻¹}) ∩
      ((((Gamma0 N).map (SpecialLinearGroup.mapGL ℝ) : Subgroup _) : Set (GL (Fin 2) ℝ)) *
        {frickeGL N * a' * (frickeGL N)⁻¹})).Nonempty) :
    frickeGL N * a * (frickeGL N)⁻¹ = frickeGL N * a' * (frickeGL N)⁻¹ := by
  obtain ⟨z, hz, hz'⟩ := h
  rw [Set.mul_singleton, Set.mem_image] at hz hz'
  obtain ⟨γ, hγ, rfl⟩ := hz
  obtain ⟨γ', hγ', hγγ'⟩ := hz'
  have hmem : ∀ δ ∈ (Gamma0 N).map (SpecialLinearGroup.mapGL ℝ),
      (frickeGL N)⁻¹ * δ * frickeGL N ∈ (Gamma0 N).map (SpecialLinearGroup.mapGL ℝ) := by
    intro δ hδ
    have e : frickeGL N * ((frickeGL N)⁻¹ * δ * frickeGL N) * (frickeGL N)⁻¹ = δ := by group
    rw [← frickeGL_mul_mul_inv_mem_iff, e]
    exact hδ
  rw [heckeCosetReps_disjoint (N := N) hp ha ha' ⟨(frickeGL N)⁻¹ * γ * frickeGL N * a,
    ⟨_, hmem γ hγ, a, rfl, rfl⟩, ⟨_, hmem γ' hγ', a', rfl, ?_⟩⟩]
  have e := congrArg (fun x => (frickeGL N)⁻¹ * x * frickeGL N) hγγ'
  simp only [mul_assoc, inv_mul_cancel, mul_one] at e
  simp only [mul_assoc]
  exact e

/-- **The Fricke involution commutes with `T_p` away from the level, in weight two.** For
`N ≥ 1`, a prime `p` not dividing `N` and every cusp form `f` of weight `2` for `Γ₀(N)` (all of
`S₂(Γ₀(N))`, not only its new subspace), `(T_p f) ∣[2] W_N = T_p (f ∣[2] W_N)`, where
`f ↦ f ∣[2] W_N` is the Fricke operator `CuspForm.fricke N 2`, with
`W_N = ModularForm.frickeGL N = !![0, -1; N, 0]`, and `T_p` is `CuspForm.heckeTLin 2`,
`f ↦ ∑_{j=0}^{p-1} f ∣[2] !![1, j; 0, p] + f ∣[2] !![p, 0; 0, 1]`.

Sources: J. E. Cremona, *Algorithms for Modular Elliptic Curves*, 2nd ed., CUP, 1997, online
edition, §2.4, pp. 18–19, for the statement on all of `S₂(Γ₀(N))`: there the `T_p`, `p ∤ N`,
and the `W_q`, `q ∣ N`, "together generate a commutative ℚ-algebra", and `W_N` is the product
of the `W_q`; H. Darmon, *Rational points on modular elliptic curves*, CBMS 101, AMS, 2004,
author's version, (2.12), p. 17, and p. 18, for the statement on the new subspace `S₂^new(N)`;
W. A. Stein, *Modular Forms: A Computational Approach*, AMS, 2007, author's version, §10.5,
p. 183, for the operator `W_N`. -/
theorem fricke_heckeTLin (hp : p.Prime) (hpN : ¬ p ∣ N)
    (f : CuspForm (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
      (CongruenceSubgroup.Gamma0 N)) 2) :
    CuspForm.fricke N 2 (CuspForm.heckeTLin 2 hp hpN f) =
      CuspForm.heckeTLin 2 hp hpN (CuspForm.fricke N 2 f) := by
  classical
  have hinj : Set.InjOn (fun a : GL (Fin 2) ℝ => frickeGL N * a * (frickeGL N)⁻¹)
      (heckeCosetReps p : Set (GL (Fin 2) ℝ)) := fun a _ a' _ h => by
    simpa using h
  have ht : (((Gamma0 N).map (SpecialLinearGroup.mapGL ℝ) : Subgroup _) : Set (GL (Fin 2) ℝ)) *
        {GeneralLinearGroup.map (Rat.castHom ℝ) (intMatrixToGL _ (det_diag_ne_zero hp))} *
        (((Gamma0 N).map (SpecialLinearGroup.mapGL ℝ) : Subgroup _) : Set (GL (Fin 2) ℝ)) =
      ⋃ b ∈ (heckeCosetReps p).image (fun a => frickeGL N * a * (frickeGL N)⁻¹),
        (((Gamma0 N).map (SpecialLinearGroup.mapGL ℝ) : Subgroup _) : Set (GL (Fin 2) ℝ)) *
          {b} := by
    rw [Finset.set_biUnion_finset_image]
    exact doubleCoset_diag_eq_iUnion_frickeGL hp hpN
  apply DFunLike.coe_injective
  rw [coe_fricke, ← doubleCosetMap_diag_eq_heckeTLin hp hpN f,
    coe_doubleCosetMap_eq_sum _ _ f ht ?_, coe_heckeTLin_apply, coe_fricke,
    ← sum_heckeCosetReps hp, SlashAction.sum_slash, Finset.sum_image hinj]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [← SlashAction.slash_mul, ← SlashAction.slash_mul, inv_mul_cancel_right]
  · intro b hb b' hb' h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hb'
    exact frickeGL_conj_disjoint hp ha ha' h

end CuspForm

end
