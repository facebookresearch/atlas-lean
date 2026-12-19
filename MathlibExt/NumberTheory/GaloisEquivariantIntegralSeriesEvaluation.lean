/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.MvPowerSeries.Trunc
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Evaluating integral power series at algebraic local points

In finitely many variables, only finitely many multiindices have bounded total degree.
If the largest coordinate norm is $r<1$, every term of total degree $m$ is bounded by
$r^m$. Ultrametricity gives the same bound on every finite sum of tail terms.
-/

namespace MathlibExt.NumberTheory
open Filter Topology Finset
open scoped NNReal

private lemma convergence {K L : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] [NormedField L] [NormedAlgebra K L] [FiniteDimensional K L]
    {d : ℕ} (f : MvPowerSeries (Fin d) K) (hf : ∀ m, ‖f.coeff m‖ ≤ 1) (x : Fin d → L)
    (hx : ∀ i, ‖x i‖ < 1) : ∃ v : L, Tendsto (fun n : ℕ ↦
      MvPolynomial.eval₂ (algebraMap K L) x (f.truncTotal n)) atTop (𝓝 v) := by
  classical
  let : CompleteSpace L := FiniteDimensional.completeSpace K L
  let : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra K
  let r := Finset.univ.sup (fun i ↦ ‖x i‖₊)
  have lt : (r:ℝ)<1 := by
    change r < (1:ℝ≥0)
    exact (Finset.sup_lt_iff (by exact zero_lt_one : (⊥:ℝ≥0)<1)).mpr fun i _ ↦ hx i
  let term (m : Fin d →₀ ℕ) := algebraMap K L (f.coeff m) * ∏ i, x i ^ (m i)
  have bnd (m) : ‖term m‖ ≤ (r:ℝ)^m.degree := by
    rw [Finsupp.degree_eq_sum,← Finset.prod_pow_eq_pow_sum]
    dsimp only [term]; rw [norm_mul,norm_algebraMap',norm_prod]
    apply (mul_le_of_le_one_left (by positivity) (hf m)).trans
    apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _); intro i _; rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (show ‖x i‖≤(r:ℝ) from
      Finset.le_sup (f := fun i ↦ ‖x i‖₊) (Finset.mem_univ i)) _
  let S (n : ℕ) := (Finsupp.finite_of_degree_lt (σ := Fin d) n).toFinset
  have sm : Summable term := by
    apply summable_iff_vanishing_norm.mpr; intro ε pos
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one pos lt
    refine ⟨S n,fun T hT ↦ lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (pow_nonneg r.coe_nonneg n) ?_) hn⟩
    intro m hm; apply (bnd m).trans; apply pow_le_pow_of_le_one r.coe_nonneg lt.le
    exact le_of_not_gt (fun h ↦ Finset.disjoint_left.mp hT hm ((Set.Finite.mem_toFinset _).mpr h))
  have lim : Tendsto S atTop atTop := by
    refine tendsto_atTop.mpr (fun T ↦ eventually_atTop.mpr ⟨T.sup Finsupp.degree+1,?_⟩)
    intro n hn m hm; apply (Set.Finite.mem_toFinset _).mpr
    exact lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := Finsupp.degree) hm)) hn
  refine ⟨_,(sm.hasSum.comp lim).congr (fun n ↦ ?_)⟩
  change ∑ m ∈ S n, term m=MvPolynomial.eval₂ (algebraMap K L) x (f.truncTotal n)
  simp [MvPowerSeries.truncTotal,MvPowerSeries.truncFinset,term,S,MvPolynomial.eval₂_monomial,
    Finsupp.prod_fintype]

/-- **Evaluating an integral multivariate series commutes with conjugation.**
Let $K$ be a complete, nontrivially normed field with an ultrametric norm, and let $L$ be a
finite-dimensional normed field extension of $K$ whose norm restricts to that of $K$ (a normed
$K$-algebra). Let $f$ be a power series over $K$ in $d$ variables whose coefficients all have
norm at most one, and let $x\in L^d$ have all coordinates of norm less than one. Then the
total-degree truncations of $f$, evaluated at $x$, converge to some $v\in L$, and for every field
automorphism $\sigma$ of $L$ fixing $K$, the truncations evaluated at $\sigma(x)$ converge to
$\sigma(v)$.

Source: Andrew V. Sutherland, MIT 18.786 *Number Theory II*, Spring 2018, Lecture 33,
Lemma 33.4, p. 3, <https://math.mit.edu/classes/18.786/2018/LectureNotes33.pdf>. The source
treats a nonarchimedean local field and its separable closure, reducing to a finite Galois
extension; the wider generality here (a complete ultrametric base field that need not be
locally compact, and any finite extension with its $K$-automorphisms) is derived here, with
integral coefficients expressed by the norm bound. -/
public theorem galois_equivariant_integral_series_evaluation (K L : Type*)
    [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedField L] [NormedAlgebra K L] [FiniteDimensional K L]
    {d : ℕ} (f : MvPowerSeries (Fin d) K) (hf : ∀ m, ‖f.coeff m‖ ≤ 1) (x : Fin d → L)
    (hx : ∀ i, ‖x i‖ < 1) : ∃ v : L,
    Tendsto (fun n : ℕ ↦ MvPolynomial.eval₂ (algebraMap K L) x (f.truncTotal n)) atTop (𝓝 v) ∧
    ∀ σ : L ≃ₐ[K] L, Tendsto (fun n : ℕ ↦
      MvPolynomial.eval₂ (algebraMap K L) (fun i ↦ σ (x i)) (f.truncTotal n)) atTop (𝓝 (σ v)) := by
  obtain ⟨v,lim⟩ := convergence f hf x hx
  refine ⟨v,lim,fun σ ↦ ?_⟩
  have cont := σ.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  apply (cont.continuousAt.tendsto.comp lim).congr; intro n
  change σ (MvPolynomial.eval₂ _ x _) = _
  exact (MvPolynomial.map_eval₂Hom (algebraMap K L) x σ.toRingHom _).trans (by
    rw [show σ.toRingHom.comp (algebraMap K L)=algebraMap K L from RingHom.ext σ.commutes]; rfl)

end MathlibExt.NumberTheory
