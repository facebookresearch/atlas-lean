/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.RingTheory.Regular.RegularSequence

/-!
# Hilbert series of polynomial quotients cut down by regular linear forms

Let `k` be a field and `J` an ideal of the polynomial ring `k[x_v : v ∈ σ]` in finitely many
variables. The degree-`m` piece of `k[x] ⧸ J` is the image of the homogeneous polynomials of
degree `m` (`MvPolynomial.gradedPiece`), and the Hilbert series of `k[x] ⧸ J` is the integer
power series `∑ₘ dim (k[x] ⧸ J)ₘ tᵐ` (`MvPolynomial.hilbertSeries`).

## Main results

* `MvPolynomial.hilbertSeries_sup_span_singleton`: if `J` is homogeneous (`Ideal.IsHomogeneous`
  for the grading by total degree) and the linear form
  `ℓ` is a nonzerodivisor modulo `J`, then the Hilbert series of `k[x] ⧸ (J + (ℓ))` is
  `(1 - t)` times that of `k[x] ⧸ J`. This is the graded exact sequence
  `0 → (k[x] ⧸ J)(-1) → k[x] ⧸ J → k[x] ⧸ (J + (ℓ)) → 0`.
* `MvPolynomial.hilbertSeries_sup_ofList`: for linear forms `ℓ₁, …, ℓ_r`, each a nonzerodivisor
  modulo `J` and the previous ones, the Hilbert series of `k[x] ⧸ (J + (ℓ₁, …, ℓ_r))` is
  `(1 - t)^r` times that of `k[x] ⧸ J`.
* `MvPolynomial.finrank_gradedPiece_sup_ofList_le`: under the same regularity hypothesis (for an
  arbitrary ideal `J`), the degree-`j` piece of `k[x] ⧸ (J + (ℓ₁, …, ℓ_r))` has dimension at
  most `C(n - r + j - 1, j)`, where `n` is the number of variables: either the quotient is
  zero, or the forms are linearly independent and every monomial of degree `j` is congruent
  modulo `(ℓ₁, …, ℓ_r)` to a combination of monomials in `n - r` of the variables.

The `PowerSeries` lemmas compute the coefficients of `(1 - t)^e` and of `(t / (1 - t))^i`, and
count the exponents with a given support by such a coefficient. `MvPolynomial.laurentCoeff a p` is
the coefficient of `p` at an integer exponent vector `a`, zero unless `a ≥ 0`; multiplying by a
monomial shifts it (`MvPolynomial.laurentCoeff_monomial_mul`).

## References

* W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, Cambridge Studies in Advanced Mathematics 39,
  Cambridge University Press, 1993, §4.1.
-/

@[expose] public section

namespace Submodule

open Module

/-- **Restricted maps with equal kernels.** For a field $k$, a finite-dimensional subspace $p$
of a $k$-vector space $M$ and two linear maps $f$, $g$ out of $M$ with the same kernel, the
images $f(p)$ and $g(p)$ have the same dimension. -/
theorem finrank_map_eq_of_ker_eq {k M N₁ N₂ : Type*} [Field k] [AddCommGroup M] [Module k M]
    [AddCommGroup N₁] [Module k N₁] [AddCommGroup N₂] [Module k N₂] (p : Submodule k M)
    [FiniteDimensional k p] (f : M →ₗ[k] N₁) (g : M →ₗ[k] N₂)
    (h : LinearMap.ker f = LinearMap.ker g) :
    finrank k (p.map f) = finrank k (p.map g) := by
  have h1 := (f.domRestrict p).finrank_range_add_finrank_ker
  have h2 := (g.domRestrict p).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, h] at h1
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h2
  omega

end Submodule

namespace PowerSeries

/-- The coefficients of $t / (1 - t) = t + t^2 + \cdots$: the coefficient of $t^n$ is $1$ for
$n \ne 0$ and $0$ for $n = 0$. -/
theorem coeff_X_mul_mk_one (n : ℕ) :
    coeff n (X * mk 1 : PowerSeries ℤ) =
      if n ≠ 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n => simp [coeff_succ_X_mul]

/-- The coefficient of $t^0$ in $(t / (1 - t))^{i+1}$ is $0$. -/
theorem coeff_zero_X_mul_mk_one_pow_succ (i : ℕ) :
    coeff 0 ((X * mk 1 : PowerSeries ℤ) ^ (i + 1)) = 0 := by
  simp [mul_pow, pow_succ, ← mul_assoc]

/-- The coefficient of $t^{m+1}$ in $(t / (1 - t))^{i+1}$ is $\binom{m}{i}$. -/
theorem coeff_succ_X_mul_mk_one_pow_succ (i m : ℕ) :
    coeff (m + 1) ((X * mk 1 : PowerSeries ℤ) ^ (i + 1)) =
      m.choose i := by
  rw [mul_pow, mk_one_pow_eq_mk_choose_add, coeff_X_pow_mul',
    coeff_mk]
  split_ifs with h
  · rw [show i + (m + 1 - (i + 1)) = m by omega]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- The coefficient of $t^r$ in $(1 - t)^e$ is $(-1)^r \binom{e}{r}$. -/
theorem coeff_one_sub_X_pow (e r : ℕ) :
    coeff r ((1 - X : PowerSeries ℤ) ^ e) =
      (-1) ^ r * (e.choose r : ℤ) := by
  induction e generalizing r with
  | zero => cases r <;> simp
  | succ e ih =>
    rw [pow_succ, mul_sub, mul_one, map_sub]
    cases r with
    | zero => simp [ih]
    | succ r =>
      rw [coeff_succ_mul_X, ih, ih, Nat.choose_succ_succ', pow_succ]
      push_cast
      ring

/-- For $i \le d$: $(1 - t)^d \, (t / (1 - t))^i = t^i (1 - t)^{d - i}$. -/
theorem one_sub_X_pow_mul_X_mul_mk_one_pow {d i : ℕ} (h : i ≤ d) :
    (1 - X : PowerSeries ℤ) ^ d * (X * mk 1) ^ i =
      X ^ i * (1 - X) ^ (d - i) := by
  have hX : (1 - X) * (X * mk 1 : PowerSeries ℤ) =
      X := by
    rw [mul_left_comm, mul_comm (1 - X) (mk 1),
      mk_one_mul_one_sub_eq_one, mul_one]
  rw [← Nat.sub_add_cancel h, pow_add, Nat.add_sub_cancel, mul_assoc, ← mul_pow, hX, mul_comm]

/-- **Monomials with a given support.** For a finite type of variables, a finite set $\tau$ of
variables and $m \in \mathbb{N}$, the number of exponents of total degree $m$ whose support is
exactly $\tau$ is the coefficient of $t^m$ in $(t / (1 - t))^{\#\tau}$. -/
theorem card_filter_support_eq_coeff {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : Finset ι)
    (m : ℕ) :
    ((((Finset.univ : Finset ι).finsuppAntidiag m).filter fun a => a.support = τ).card : ℤ) =
      coeff m ((X * mk 1 : PowerSeries ℤ) ^ τ.card) := by
  rw [← Finset.prod_const, coeff_prod]
  simp_rw [coeff_X_mul_mk_one, Finset.prod_boole]
  trans (((τ.finsuppAntidiag m).filter fun x => ∀ i ∈ τ, x i ≠ 0).card : ℤ)
  swap
  · rw [Finset.natCast_card_filter]
    exact Finset.sum_congr rfl fun _ _ => by congr
  rw [Nat.cast_inj]
  congr 1
  ext l
  simp only [Finset.mem_filter, Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true]
  constructor
  · rintro ⟨hm, rfl⟩
    refine ⟨⟨?_, subset_rfl⟩, fun i hi => Finsupp.mem_support_iff.mp hi⟩
    rw [← hm]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simpa using hi
  · rintro ⟨⟨hm, hsub⟩, hpos⟩
    have hτ : l.support = τ :=
      le_antisymm hsub fun i hi => Finsupp.mem_support_iff.mpr (hpos i hi)
    refine ⟨?_, hτ⟩
    rw [← hm, ← hτ]
    exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simpa using hi).symm

end PowerSeries

namespace MvPolynomial

open Module

variable {σ k : Type*}

/-! ### Degree pieces and Hilbert series -/

/-- **Degree piece of a quotient of a polynomial ring.** For a commutative ring $k$, an ideal
$J$ of the polynomial ring $k[x_v : v \in \sigma]$ and $m \in \mathbb{N}$, the degree-$m$ piece
of $k[x] / J$: the $k$-submodule of $k[x] / J$ that is the image of the homogeneous polynomials
of degree $m$ under the quotient map. -/
noncomputable def gradedPiece [CommRing k] (J : Ideal (MvPolynomial σ k)) (m : ℕ) :
    Submodule k (MvPolynomial σ k ⧸ J) :=
  (homogeneousSubmodule σ k m).map (Ideal.Quotient.mkₐ k J).toLinearMap

/-- **Hilbert series of a quotient of a polynomial ring.** For a field $k$ and an ideal $J$ of
$k[x_v : v \in \sigma]$, the formal power series $\sum_{m \ge 0} \dim_k (k[x]/J)_m \, t^m$ with
integer coefficients, where $(k[x]/J)_m$ is the degree-$m$ piece (`gradedPiece`). -/
noncomputable def hilbertSeries [Field k] (J : Ideal (MvPolynomial σ k)) : PowerSeries ℤ :=
  PowerSeries.mk fun m => (finrank k (gradedPiece J m) : ℤ)

/-- The homogeneous polynomials of degree $m$ in finitely many variables over a field form a
finite-dimensional vector space. -/
instance finiteDimensional_homogeneousSubmodule [Field k] [Finite σ] (m : ℕ) :
    FiniteDimensional k (homogeneousSubmodule σ k m) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg σ k m)

/-- The polynomials supported on a finite set $T$ of exponents form a finite-dimensional vector
space over a field. -/
instance finiteDimensional_supported_finset [Field k] (T : Finset (σ →₀ ℕ)) :
    FiniteDimensional k (AddMonoidAlgebra.supported k k (T : Set (σ →₀ ℕ)) :
      Submodule k (MvPolynomial σ k)) :=
  Module.Finite.equiv (AddMonoidAlgebra.supportedEquivFinsupp (T : Set (σ →₀ ℕ))).symm

/-- The kernel of the quotient map $k[x] \to k[x]/J$, as a $k$-linear map, is $J$. -/
theorem ker_quotient_mkₐ_toLinearMap [CommRing k] (J : Ideal (MvPolynomial σ k)) :
    LinearMap.ker (Ideal.Quotient.mkₐ k J).toLinearMap = J.restrictScalars k := by
  ext f
  simp [Ideal.Quotient.eq_zero_iff_mem]

/-- **Rank–nullity for degree pieces.** For a field $k$, finitely many variables, an ideal $J$
and $m \in \mathbb{N}$:
$\dim (k[x]/J)_m + \dim (k[x]_m \cap J) = \dim k[x]_m$, where $k[x]_m$ is the space of
homogeneous polynomials of degree $m$. -/
theorem finrank_gradedPiece_add_finrank_inf [Field k] [Finite σ] (J : Ideal (MvPolynomial σ k))
    (m : ℕ) :
    finrank k (gradedPiece J m) +
        finrank k ↥(homogeneousSubmodule σ k m ⊓ J.restrictScalars k) =
      finrank k (homogeneousSubmodule σ k m) := by
  have h := LinearMap.rank_map_add_rank_inf_ker (Ideal.Quotient.mkₐ k J).toLinearMap
    (homogeneousSubmodule σ k m)
  rw [ker_quotient_mkₐ_toLinearMap] at h
  have : FiniteDimensional k (gradedPiece J m) := by unfold gradedPiece; infer_instance
  have : FiniteDimensional k ↥(homogeneousSubmodule σ k m ⊓ J.restrictScalars k) :=
    Submodule.finiteDimensional_inf_left _ _
  rw [← finrank_eq_rank, ← finrank_eq_rank, ← finrank_eq_rank] at h
  exact_mod_cast h

/-- **Degree pieces along an algebra map.** For a field $k$, finitely many variables, a
$k$-algebra homomorphism $\varphi : k[x] \to A$ with kernel $J$ and $m \in \mathbb{N}$, the
image under $\varphi$ of the homogeneous polynomials of degree $m$ has the same dimension as the
degree-$m$ piece of $k[x]/J$. -/
theorem finrank_map_homogeneousSubmodule_of_ker_eq [Field k] [Finite σ] {A : Type*} [CommRing A]
    [Algebra k A] (φ : MvPolynomial σ k →ₐ[k] A) {J : Ideal (MvPolynomial σ k)}
    (hφ : RingHom.ker φ = J) (m : ℕ) :
    finrank k ((homogeneousSubmodule σ k m).map φ.toLinearMap) =
      finrank k (gradedPiece J m) := by
  refine Submodule.finrank_map_eq_of_ker_eq _ _ _ ?_
  rw [ker_quotient_mkₐ_toLinearMap]
  ext f
  simp [← hφ, RingHom.mem_ker]

/-- The degree pieces of the zero ring $k[x]/k[x]$ are zero. -/
theorem finrank_gradedPiece_top [Field k] (m : ℕ) :
    finrank k (gradedPiece (⊤ : Ideal (MvPolynomial σ k)) m) = 0 := by
  have : Subsingleton (MvPolynomial σ k ⧸ (⊤ : Ideal (MvPolynomial σ k))) :=
    Ideal.Quotient.subsingleton_iff.mpr rfl
  exact finrank_zero_of_subsingleton

/-! ### Counting monomials -/

/-- The polynomials over a field $k$ supported on a finite set $T$ of exponents form a
$k$-vector space of dimension $\#T$. -/
theorem finrank_supported_finset [Field k] (T : Finset (σ →₀ ℕ)) :
    finrank k (AddMonoidAlgebra.supported k k (T : Set (σ →₀ ℕ)) :
      Submodule k (MvPolynomial σ k)) = T.card := by
  rw [LinearEquiv.finrank_eq (AddMonoidAlgebra.supportedEquivFinsupp (T : Set (σ →₀ ℕ))),
    finrank_finsupp_self]
  simp

/-- The monomial $x^a$ is supported on every set of exponents containing $a$. -/
theorem monomial_one_mem_supported [CommSemiring k] {a : σ →₀ ℕ} {s : Set (σ →₀ ℕ)}
    (ha : a ∈ s) : monomial a (1 : k) ∈ AddMonoidAlgebra.supported k k s := by
  rw [AddMonoidAlgebra.mem_supported, ← single_eq_monomial, AddMonoidAlgebra.coeff_single]
  intro x hx
  have := Finset.mem_singleton.mp (Finsupp.support_single_subset (Finset.mem_coe.mp hx))
  exact this ▸ ha

/-- For finitely many variables, the exponents of total degree $m$ are the members of
`Finset.univ.finsuppAntidiag m`. -/
theorem coe_finsuppAntidiag_univ [Fintype σ] [DecidableEq σ] (m : ℕ) :
    ((Finset.univ : Finset σ).finsuppAntidiag m : Set (σ →₀ ℕ)) = {d | d.degree = m} := by
  ext d
  simp [Finsupp.degree_eq_sum]

/-- For finitely many variables and a field $k$, the homogeneous polynomials of degree $m$ form
a space whose dimension is the number of exponents of total degree $m$. -/
theorem finrank_homogeneousSubmodule [Field k] [Fintype σ] [DecidableEq σ] (m : ℕ) :
    finrank k (homogeneousSubmodule σ k m) =
      ((Finset.univ : Finset σ).finsuppAntidiag m).card := by
  rw [homogeneousSubmodule_eq_finsupp_supported, ← coe_finsuppAntidiag_univ,
    finrank_supported_finset]

/-- For $n$ variables and a field $k$, the linear forms (homogeneous polynomials of degree $1$)
form a space of dimension $n$. -/
theorem finrank_homogeneousSubmodule_one [Field k] [Fintype σ] :
    finrank k (homogeneousSubmodule σ k 1) = Fintype.card σ := by
  classical
  rw [finrank_homogeneousSubmodule, Finset.card_finsuppAntidiag_nat_eq_choose]
  simp

/-! ### Cutting down by a regular linear form -/

/-- **Homogeneous components of a product with a linear form.** If $\ell$ is homogeneous of
degree $1$, then the degree-$(n+1)$ component of $\ell h$ is $\ell$ times the degree-$n$
component of $h$. -/
theorem homogeneousComponent_mul_of_isHomogeneous_one [CommRing k] {ℓ : MvPolynomial σ k}
    (hℓ : ℓ.IsHomogeneous 1) (h : MvPolynomial σ k) (n : ℕ) :
    homogeneousComponent (n + 1) (ℓ * h) = ℓ * homogeneousComponent n h := by
  conv_lhs => rw [← sum_homogeneousComponent h, Finset.mul_sum, map_sum]
  have key : ∀ i, homogeneousComponent (n + 1) (ℓ * homogeneousComponent i h) =
      if i = n then ℓ * homogeneousComponent n h else 0 := by
    intro i
    rw [homogeneousComponent_of_mem (hℓ.mul (homogeneousComponent_isHomogeneous i h))]
    by_cases hi : i = n
    · subst hi
      simp [add_comm]
    · rw [ite_eq_right (by omega), ite_eq_right hi]
  simp_rw [key]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [homogeneousComponent_eq_zero, mul_zero]
    simp only [Finset.mem_range] at hn
    omega

/-- If $\ell$ is homogeneous of degree $1$, then the degree-$0$ component of $\ell h$ is
zero. -/
theorem homogeneousComponent_zero_mul_of_isHomogeneous_one [CommRing k] {ℓ : MvPolynomial σ k}
    (hℓ : ℓ.IsHomogeneous 1) (h : MvPolynomial σ k) :
    homogeneousComponent 0 (ℓ * h) = 0 := by
  conv_lhs => rw [← sum_homogeneousComponent h, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [homogeneousComponent_of_mem (hℓ.mul (homogeneousComponent_isHomogeneous i h)),
    ite_eq_right (by omega)]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- **Adding a linear form keeps an ideal homogeneous.** If the ideal $J$ is homogeneous for the
grading by total degree and $\ell$ is homogeneous of degree $1$, then $J + (\ell)$ is
homogeneous. -/
theorem isHomogeneous_sup_span_singleton [CommRing k] {J : Ideal (MvPolynomial σ k)}
    (hJ : J.IsHomogeneous (homogeneousSubmodule σ k)) {ℓ : MvPolynomial σ k}
    (hℓ : ℓ.IsHomogeneous 1) :
    (J ⊔ Ideal.span {ℓ}).IsHomogeneous (homogeneousSubmodule σ k) :=
  hJ.sup (Ideal.homogeneous_span _ _ fun x hx =>
    ⟨1, (mem_homogeneousSubmodule 1 x).mpr (Set.mem_singleton_iff.mp hx ▸ hℓ)⟩)

section Finite

variable [Field k] [Finite σ]

/-- **Degree zero after cutting by a linear form.** If the ideal $J$ is homogeneous and $\ell$ is
homogeneous of degree $1$, then
$\dim (k[x]/(J + (\ell)))_0 = \dim (k[x]/J)_0$. -/
theorem finrank_gradedPiece_sup_span_singleton_zero {J : Ideal (MvPolynomial σ k)}
    (hJ : J.IsHomogeneous (homogeneousSubmodule σ k)) {ℓ : MvPolynomial σ k}
    (hℓ : ℓ.IsHomogeneous 1) :
    finrank k (gradedPiece (J ⊔ Ideal.span {ℓ}) 0) = finrank k (gradedPiece J 0) := by
  have hQ : homogeneousSubmodule σ k 0 ⊓ (J ⊔ Ideal.span {ℓ}).restrictScalars k =
      homogeneousSubmodule σ k 0 ⊓ J.restrictScalars k := by
    refine le_antisymm (fun f hf => ⟨hf.1, ?_⟩)
      (inf_le_inf_left _ (Submodule.restrictScalars_mono k le_sup_left))
    obtain ⟨hf0, hf⟩ := hf
    obtain ⟨g, hg, x, hx, rfl⟩ := Submodule.mem_sup.mp hf
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    have := homogeneousComponent_eq_self (n := 0) hf0
    rw [map_add, mul_comm a ℓ, homogeneousComponent_zero_mul_of_isHomogeneous_one hℓ,
      add_zero] at this
    rw [mul_comm a ℓ, ← this]
    exact homogeneousComponent_mem_of_mem hJ hg 0
  have h1 := finrank_gradedPiece_add_finrank_inf (J ⊔ Ideal.span {ℓ}) 0
  have h2 := finrank_gradedPiece_add_finrank_inf J 0
  rw [hQ] at h1
  omega

/-- **Hilbert function after cutting by a regular linear form.** If the ideal $J$ is homogeneous
(for the grading by total degree), $\ell$ is homogeneous of degree $1$ and $\ell$ is a
nonzerodivisor modulo $J$ ($\ell h \in J$ implies $h \in J$), then for every $m$,
$\dim (k[x]/(J + (\ell)))_{m+1} + \dim (k[x]/J)_m = \dim (k[x]/J)_{m+1}$. -/
theorem finrank_gradedPiece_sup_span_singleton_succ {J : Ideal (MvPolynomial σ k)}
    (hJ : J.IsHomogeneous (homogeneousSubmodule σ k)) {ℓ : MvPolynomial σ k}
    (hℓ : ℓ.IsHomogeneous 1) (hreg : ∀ h, ℓ * h ∈ J → h ∈ J) (m : ℕ) :
    finrank k (gradedPiece (J ⊔ Ideal.span {ℓ}) (m + 1)) + finrank k (gradedPiece J m) =
      finrank k (gradedPiece J (m + 1)) := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · have hJt : J = ⊤ := (Ideal.eq_top_iff_one J).mpr (hreg 1 (by simp))
    subst hJt
    rw [show (⊤ : Ideal (MvPolynomial σ k)) ⊔ Ideal.span {0} = ⊤ from
      top_le_iff.mp le_sup_left]
    simp [finrank_gradedPiece_top]
  have hL : Function.Injective (LinearMap.mulLeft k ℓ) := mul_right_injective₀ hℓ0
  have hmem : ∀ h ∈ homogeneousSubmodule σ k m, ℓ * h ∈ homogeneousSubmodule σ k (m + 1) :=
    fun h hh => by
      have := hℓ.mul hh
      rwa [add_comm] at this
  have E1 : homogeneousSubmodule σ k (m + 1) ⊓ (J ⊔ Ideal.span {ℓ}).restrictScalars k =
      homogeneousSubmodule σ k (m + 1) ⊓ J.restrictScalars k ⊔
        (homogeneousSubmodule σ k m).map (LinearMap.mulLeft k ℓ) := by
    apply le_antisymm
    · rintro f ⟨hf1, hf⟩
      obtain ⟨g, hg, x, hx, rfl⟩ := Submodule.mem_sup.mp hf
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      have := homogeneousComponent_eq_self (n := m + 1) hf1
      rw [map_add, mul_comm a ℓ, homogeneousComponent_mul_of_isHomogeneous_one hℓ] at this
      rw [mul_comm a ℓ, ← this]
      exact Submodule.add_mem_sup
        ⟨homogeneousComponent_mem _ _, homogeneousComponent_mem_of_mem hJ hg _⟩
        ⟨_, homogeneousComponent_mem _ _, rfl⟩
    · refine sup_le (inf_le_inf_left _ (Submodule.restrictScalars_mono k le_sup_left)) ?_
      rintro _ ⟨h, hh, rfl⟩
      exact ⟨hmem h hh, Ideal.mem_sup_right
        (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self ℓ))⟩
  have E2 : homogeneousSubmodule σ k (m + 1) ⊓ J.restrictScalars k ⊓
        (homogeneousSubmodule σ k m).map (LinearMap.mulLeft k ℓ) =
      (homogeneousSubmodule σ k m ⊓ J.restrictScalars k).map (LinearMap.mulLeft k ℓ) := by
    apply le_antisymm
    · rintro _ ⟨⟨-, hJ'⟩, ⟨h, hh, rfl⟩⟩
      exact ⟨h, ⟨hh, hreg h hJ'⟩, rfl⟩
    · rintro _ ⟨h, ⟨hh, hhJ⟩, rfl⟩
      exact ⟨⟨hmem h hh, Ideal.mul_mem_left _ _ hhJ⟩, ⟨h, hh, rfl⟩⟩
  have e1 := LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective _ hL (homogeneousSubmodule σ k m))
  have e2 := LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective _ hL (homogeneousSubmodule σ k m ⊓ J.restrictScalars k))
  have hs := Submodule.finrank_sup_add_finrank_inf_eq
    (homogeneousSubmodule σ k (m + 1) ⊓ J.restrictScalars k)
    ((homogeneousSubmodule σ k m).map (LinearMap.mulLeft k ℓ))
  rw [← E1, E2] at hs
  have h1 := finrank_gradedPiece_add_finrank_inf (J ⊔ Ideal.span {ℓ}) (m + 1)
  have h2 := finrank_gradedPiece_add_finrank_inf J m
  have h3 := finrank_gradedPiece_add_finrank_inf J (m + 1)
  omega

/-- **Hilbert series after cutting by a regular linear form.** If the ideal $J$ is homogeneous
(for the grading by total degree), $\ell$ is homogeneous of degree $1$ and $\ell$ is a
nonzerodivisor modulo $J$ ($\ell h \in J$ implies $h \in J$), then
$H_{k[x]/(J + (\ell))}(t) = (1 - t) \, H_{k[x]/J}(t)$. -/
theorem hilbertSeries_sup_span_singleton {J : Ideal (MvPolynomial σ k)}
    (hJ : J.IsHomogeneous (homogeneousSubmodule σ k)) {ℓ : MvPolynomial σ k}
    (hℓ : ℓ.IsHomogeneous 1) (hreg : ∀ h, ℓ * h ∈ J → h ∈ J) :
    hilbertSeries (J ⊔ Ideal.span {ℓ}) = (1 - PowerSeries.X) * hilbertSeries J := by
  ext n
  rw [sub_mul, one_mul, map_sub]
  cases n with
  | zero =>
    simp [hilbertSeries, finrank_gradedPiece_sup_span_singleton_zero hJ hℓ]
  | succ m =>
    have := finrank_gradedPiece_sup_span_singleton_succ hJ hℓ hreg m
    simp only [hilbertSeries, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul]
    omega

/-- **Hilbert series after cutting by a regular sequence of linear forms.** If the ideal $J$
is homogeneous (for the grading by total degree), every member of the list
$\ell = [\ell_0, \dots, \ell_{r-1}]$ is homogeneous of degree $1$, and each $\ell_i$ is a
nonzerodivisor modulo $J + (\ell_0, \dots, \ell_{i-1})$, then
$H_{k[x]/(J + (\ell_0, \dots, \ell_{r-1}))}(t) = (1 - t)^r \, H_{k[x]/J}(t)$. -/
theorem hilbertSeries_sup_ofList {J : Ideal (MvPolynomial σ k)}
    (hJ : J.IsHomogeneous (homogeneousSubmodule σ k)) {ℓ : List (MvPolynomial σ k)}
    (hℓ : ∀ x ∈ ℓ, x.IsHomogeneous 1)
    (hreg : ∀ i (hi : i < ℓ.length), ∀ h, ℓ[i] * h ∈ J ⊔ Ideal.ofList (ℓ.take i) →
      h ∈ J ⊔ Ideal.ofList (ℓ.take i)) :
    hilbertSeries (J ⊔ Ideal.ofList ℓ) = (1 - PowerSeries.X) ^ ℓ.length * hilbertSeries J := by
  induction ℓ generalizing J with
  | nil => simp
  | cons a t ih =>
    have ha : a.IsHomogeneous 1 := hℓ a (by simp)
    have h0 : ∀ h, a * h ∈ J → h ∈ J := by
      have := hreg 0 (by simp)
      simp only [List.take_zero, Ideal.ofList_nil, sup_bot_eq, List.getElem_cons_zero] at this
      exact this
    have hJ' := isHomogeneous_sup_span_singleton hJ ha
    have key := ih hJ' (fun x hx => hℓ x (by simp [hx])) (fun i hi h => by
      have := hreg (i + 1) (by simpa using hi) h
      simpa [Ideal.ofList_cons, sup_assoc] using this)
    rw [Ideal.ofList_cons, ← sup_assoc, key, hilbertSeries_sup_span_singleton hJ ha h0,
      List.length_cons, pow_succ, mul_assoc]

end Finite

/-! ### An upper bound from linear independence -/

/-- **Regular linear forms are linearly independent.** If $J + (\ell_0, \dots, \ell_{r-1})$ is a
proper ideal and each $\ell_i$ is a nonzerodivisor modulo $J + (\ell_0, \dots, \ell_{i-1})$, then
the members of $\ell$ are pairwise distinct and linearly independent over $k$. -/
theorem linearIndepOn_id_and_nodup_of_regular [Field k] {J : Ideal (MvPolynomial σ k)}
    {ℓ : List (MvPolynomial σ k)} (hne : J ⊔ Ideal.ofList ℓ ≠ ⊤)
    (hreg : ∀ i (hi : i < ℓ.length), ∀ h, ℓ[i] * h ∈ J ⊔ Ideal.ofList (ℓ.take i) →
      h ∈ J ⊔ Ideal.ofList (ℓ.take i)) :
    LinearIndepOn k id {x | x ∈ ℓ} ∧ ℓ.Nodup := by
  have hnot : ∀ i (hi : i < ℓ.length), ℓ[i] ∉ Submodule.span k {x | x ∈ ℓ.take i} := by
    intro i hi hmem
    apply hne
    have h1 : ℓ[i] * 1 ∈ J ⊔ Ideal.ofList (ℓ.take i) := by
      rw [mul_one]
      exact Ideal.mem_sup_right (Submodule.span_le_restrictScalars k _ _ hmem)
    have h2 := (Ideal.eq_top_iff_one _).mpr (hreg i hi 1 h1)
    refine top_le_iff.mp (h2 ▸ sup_le_sup_left (Ideal.span_mono fun x hx => ?_) J)
    exact List.mem_of_mem_take hx
  have key : ∀ i, i ≤ ℓ.length →
      LinearIndepOn k id {x | x ∈ ℓ.take i} ∧ (ℓ.take i).Nodup := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      obtain ⟨hli, hnd⟩ := ih (by omega)
      have hlt : i < ℓ.length := by omega
      rw [List.take_succ_eq_append_getElem hlt]
      have hnmem : ℓ[i] ∉ ℓ.take i := fun h => hnot i hlt (Submodule.subset_span h)
      have hset : {x | x ∈ ℓ.take i ++ [ℓ[i]]} = insert ℓ[i] {x | x ∈ ℓ.take i} := by
        ext x
        simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_singleton, Set.mem_insert_iff,
          or_comm]
      refine ⟨hset ▸ hli.id_insert (hnot i hlt), ?_⟩
      rw [List.nodup_append]
      exact ⟨hnd, List.nodup_singleton _, fun a ha b hb => by
        rw [List.mem_singleton] at hb
        rintro rfl
        exact hnmem (hb ▸ ha)⟩
  simpa using key ℓ.length le_rfl

/-- **Completing linear forms by variables.** If the linear forms $\ell_0, \dots, \ell_{r-1}$
in $n$ variables are pairwise distinct and linearly independent, there is a set $W$ of variables
with $r + \#W \le n$ such that every variable $x_v$ lies in the $k$-span of the $\ell_i$ and the
$x_w$, $w \in W$. -/
theorem exists_finset_span_X_of_linearIndepOn [Field k] [Fintype σ]
    {ℓ : List (MvPolynomial σ k)} (hℓ : ∀ x ∈ ℓ, x.IsHomogeneous 1)
    (hli : LinearIndepOn k id {x | x ∈ ℓ}) (hnd : ℓ.Nodup) :
    ∃ W : Finset σ, ℓ.length + W.card ≤ Fintype.card σ ∧
      ∀ v, X v ∈ Submodule.span k ({x | x ∈ ℓ} ∪ X '' (W : Set σ)) := by
  classical
  obtain ⟨b, hbt, hsb, htb, hb⟩ := exists_linearIndepOn_id_extension hli
    (Set.subset_union_left (t := Set.range (X : σ → MvPolynomial σ k)))
  set W : Finset σ := Finset.univ.filter fun v => X v ∈ b ∧ X v ∉ ℓ
  refine ⟨W, ?_, fun v => ?_⟩
  · set F : Finset (MvPolynomial σ k) := ℓ.toFinset ∪ W.image X
    have hFb : (F : Set (MvPolynomial σ k)) ⊆ b := by
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact hsb (List.mem_toFinset.mp h)
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
        exact (Finset.mem_filter.mp hv).2.1
    have hdisj : Disjoint ℓ.toFinset (W.image X) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx'
      exact (Finset.mem_filter.mp hv).2.2 (List.mem_toFinset.mp hx)
    have hcard : F.card = ℓ.length + W.card := by
      rw [Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup hnd,
        Finset.card_image_of_injective _ X_injective]
    have hle : Submodule.span k (F : Set (MvPolynomial σ k)) ≤ homogeneousSubmodule σ k 1 := by
      rw [Submodule.span_le]
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact hℓ x (List.mem_toFinset.mp h)
      · obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp h
        exact isHomogeneous_X k v
    have := Submodule.finrank_mono hle
    rwa [finrank_span_finset_eq_card (hb.mono hFb), finrank_homogeneousSubmodule_one,
      hcard] at this
  · refine Submodule.span_mono ?_ (htb (Set.mem_union_right _ ⟨v, rfl⟩))
    intro x hx
    rcases hbt hx with h | ⟨w, rfl⟩
    · exact Or.inl h
    · by_cases hw : X w ∈ ℓ
      · exact Or.inl hw
      · exact Or.inr ⟨w, by simp [W, hx, hw], rfl⟩

/-- The product of a polynomial supported on exponents in $W$ of degree $i$ and one supported
on exponents in $W$ of degree $j$ is supported on exponents in $W$ of degree $i + j$. Here an
exponent "in $W$ of degree $i$" is a member of `W.finsuppAntidiag i`: its support lies in $W$
and its entries sum to $i$. -/
theorem mul_mem_supported_finsuppAntidiag [CommSemiring k] [DecidableEq σ] {W : Finset σ} {i j : ℕ}
    {p q : MvPolynomial σ k}
    (hp : p ∈ AddMonoidAlgebra.supported k k (W.finsuppAntidiag i : Set (σ →₀ ℕ)))
    (hq : q ∈ AddMonoidAlgebra.supported k k (W.finsuppAntidiag j : Set (σ →₀ ℕ))) :
    p * q ∈ AddMonoidAlgebra.supported k k (W.finsuppAntidiag (i + j) : Set (σ →₀ ℕ)) := by
  rw [AddMonoidAlgebra.mem_supported] at hp hq ⊢
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul p q hx)
  have ha' := Finset.mem_finsuppAntidiag.mp (hp ha)
  have hb' := Finset.mem_finsuppAntidiag.mp (hq hb)
  refine Finset.mem_finsuppAntidiag.mpr ⟨?_, ?_⟩
  · rw [← ha'.1, ← hb'.1, ← Finset.sum_add_distrib]
    rfl
  · exact Finsupp.support_add.trans (Finset.union_subset ha'.2 hb'.2)

/-- **Reducing monomials modulo an ideal.** Let $L$ be an ideal and $W$ a set of variables such
that every variable $x_v$ is congruent modulo $L$ to a linear combination of the $x_w$,
$w \in W$. Then every homogeneous polynomial of degree $j$ is congruent modulo $L$ to a linear
combination of monomials of degree $j$ in the variables $x_w$, $w \in W$. -/
theorem homogeneousSubmodule_le_sup_supported [CommSemiring k] [DecidableEq σ]
    {L : Ideal (MvPolynomial σ k)} {W : Finset σ}
    (hX : ∀ v, X v ∈ L.restrictScalars k ⊔
      AddMonoidAlgebra.supported k k (W.finsuppAntidiag 1 : Set (σ →₀ ℕ))) (j : ℕ) :
    homogeneousSubmodule σ k j ≤ L.restrictScalars k ⊔
      AddMonoidAlgebra.supported k k (W.finsuppAntidiag j : Set (σ →₀ ℕ)) := by
  set M : ℕ → Submodule k (MvPolynomial σ k) := fun j => L.restrictScalars k ⊔
      AddMonoidAlgebra.supported k k (W.finsuppAntidiag j : Set (σ →₀ ℕ)) with hM
  have hmul : ∀ {x y : MvPolynomial σ k} {j : ℕ}, x ∈ M 1 → y ∈ M j → x * y ∈ M (1 + j) := by
    intro x y j hx hy
    obtain ⟨n1, hn1, s1, hs1, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨n2, hn2, s2, hs2, rfl⟩ := Submodule.mem_sup.mp hy
    rw [show (n1 + s1) * (n2 + s2) = (n1 * (n2 + s2) + s1 * n2) + s1 * s2 by ring]
    refine Submodule.add_mem_sup (add_mem ?_ ?_) (mul_mem_supported_finsuppAntidiag hs1 hs2)
    · exact L.mul_mem_right _ hn1
    · exact L.mul_mem_left _ hn2
  have hmono : ∀ a : σ →₀ ℕ, monomial a (1 : k) ∈ M a.degree := by
    intro a
    induction a using Finsupp.induction with
    | zero => exact Submodule.mem_sup_right (monomial_one_mem_supported (by simp))
    | single_add v b f _ _ ih =>
      rw [monomial_single_add, map_add, Finsupp.degree_single]
      clear * - hX hmul ih
      induction b with
      | zero => simpa using ih
      | succ b ihb =>
        rw [pow_succ', mul_assoc, show b + 1 + f.degree = 1 + (b + f.degree) by omega]
        exact hmul (hX v) ihb
  rw [homogeneousSubmodule_eq_finsupp_supported, AddMonoidAlgebra.supported_eq_span_single,
    Submodule.span_le]
  rintro _ ⟨d, hd, rfl⟩
  have := hmono d
  rw [Set.mem_ofPred_eq] at hd
  rw [hd] at this
  exact this

/-- **Upper bound for the Hilbert function after cutting by regular linear forms.** Let $k$ be a
field, $J$ an ideal of the polynomial ring in $n$ variables over $k$, and
$\ell = [\ell_0, \dots, \ell_{r-1}]$ a list of polynomials homogeneous of degree $1$ such that
each $\ell_i$ is a nonzerodivisor modulo $J + (\ell_0, \dots, \ell_{i-1})$. Then for every $j$,
$$\dim_k \bigl(k[x]/(J + (\ell_0, \dots, \ell_{r-1}))\bigr)_j \le \binom{n - r + j - 1}{j},$$
with natural-number (truncated) subtraction; for $r = n$ and $j \ge 1$ the bound is $0$. -/
theorem finrank_gradedPiece_sup_ofList_le [Field k] [Fintype σ]
    {J : Ideal (MvPolynomial σ k)} {ℓ : List (MvPolynomial σ k)}
    (hℓ : ∀ x ∈ ℓ, x.IsHomogeneous 1)
    (hreg : ∀ i (hi : i < ℓ.length), ∀ h, ℓ[i] * h ∈ J ⊔ Ideal.ofList (ℓ.take i) →
      h ∈ J ⊔ Ideal.ofList (ℓ.take i)) (j : ℕ) :
    finrank k (gradedPiece (J ⊔ Ideal.ofList ℓ) j) ≤
      (Fintype.card σ - ℓ.length + j - 1).choose j := by
  classical
  by_cases htop : J ⊔ Ideal.ofList ℓ = ⊤
  · rw [htop, finrank_gradedPiece_top]
    exact Nat.zero_le _
  obtain ⟨hli, hnd⟩ := linearIndepOn_id_and_nodup_of_regular htop hreg
  obtain ⟨W, hW, hspan⟩ := exists_finset_span_X_of_linearIndepOn hℓ hli hnd
  have hX : ∀ v, X v ∈ (Ideal.ofList ℓ).restrictScalars k ⊔
      AddMonoidAlgebra.supported k k (W.finsuppAntidiag 1 : Set (σ →₀ ℕ)) := by
    intro v
    refine Submodule.span_le.mpr (Set.union_subset ?_ ?_) (hspan v)
    · intro x hx
      exact Submodule.mem_sup_left (Ideal.subset_span hx)
    · rintro _ ⟨w, hw, rfl⟩
      rw [Finset.mem_coe] at hw
      refine Submodule.mem_sup_right (monomial_one_mem_supported ?_)
      simp [Finset.sum_eq_single_of_mem w hw (fun b _ hb => Finsupp.single_eq_of_ne hb), hw]
  have hR := homogeneousSubmodule_le_sup_supported hX j
  have hle : gradedPiece (J ⊔ Ideal.ofList ℓ) j ≤
      (AddMonoidAlgebra.supported k k (W.finsuppAntidiag j : Set (σ →₀ ℕ))).map
        (Ideal.Quotient.mkₐ k (J ⊔ Ideal.ofList ℓ)).toLinearMap := by
    refine (Submodule.map_mono hR).trans ?_
    rw [Submodule.map_sup]
    refine sup_le ?_ le_rfl
    rintro _ ⟨x, hx, rfl⟩
    have : Ideal.Quotient.mkₐ k (J ⊔ Ideal.ofList ℓ) x = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right hx)
    simp [this]
  refine (Submodule.finrank_mono hle).trans ((Submodule.finrank_map_le _ _).trans ?_)
  rw [finrank_supported_finset, Finset.card_finsuppAntidiag_nat_eq_choose]
  exact Nat.choose_le_choose j (by omega)

/-! ### Laurent coefficients -/

section LaurentCoeff

variable [Fintype σ] {R : Type*} [CommSemiring R]

/-- The exponent vector `(max(a_v, 0))_v` of an integer vector `a`. -/
noncomputable def toNatExp (a : σ → ℤ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => (a v).toNat

/-- The entries of `toNatExp a` are `max(a_v, 0)`. -/
@[simp] theorem toNatExp_apply (a : σ → ℤ) (v : σ) : toNatExp a v = (a v).toNat := by
  simp [toNatExp]

/-- **Laurent coefficient.** For an integer vector `a` and a polynomial `p` over a commutative
semiring `R`, the coefficient of `p` at the monomial `x^a` when `a ≥ 0`, and `0` otherwise. -/
noncomputable def laurentCoeff (a : σ → ℤ) (p : MvPolynomial σ R) : R :=
  if 0 ≤ a then p.coeff (toNatExp a) else 0

/-- Laurent coefficients are additive. -/
theorem laurentCoeff_add (a : σ → ℤ) (p q : MvPolynomial σ R) :
    laurentCoeff a (p + q) = laurentCoeff a p + laurentCoeff a q := by
  unfold laurentCoeff; split_ifs <;> simp

/-- Laurent coefficients are `R`-linear. -/
theorem laurentCoeff_C_mul (a : σ → ℤ) (c : R) (p : MvPolynomial σ R) :
    laurentCoeff a (C c * p) = c * laurentCoeff a p := by
  unfold laurentCoeff; split_ifs <;> simp [coeff_C_mul]

/-- The Laurent coefficients of `0` vanish. -/
theorem laurentCoeff_zero (a : σ → ℤ) : laurentCoeff a (0 : MvPolynomial σ R) = 0 := by
  unfold laurentCoeff; split_ifs <;> simp

/-- Laurent coefficients commute with finite sums. -/
theorem laurentCoeff_sum {α : Type*} (s : Finset α) (a : σ → ℤ) (p : α → MvPolynomial σ R) :
    laurentCoeff a (∑ j ∈ s, p j) = ∑ j ∈ s, laurentCoeff a (p j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [laurentCoeff_zero]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, laurentCoeff_add, ih]

/-- The Laurent coefficient at a vector with a negative entry is `0`. -/
theorem laurentCoeff_of_not_nonneg {a : σ → ℤ} (ha : ¬ 0 ≤ a) (p : MvPolynomial σ R) :
    laurentCoeff a p = 0 := by
  simp [laurentCoeff, ha]

/-- At a natural exponent vector `b`, the Laurent coefficient is the coefficient at `x^b`. -/
theorem laurentCoeff_natCast (b : σ →₀ ℕ) (p : MvPolynomial σ R) :
    laurentCoeff (fun v => (b v : ℤ)) p = p.coeff b := by
  have h0 : (0 : σ → ℤ) ≤ fun v => (b v : ℤ) := fun v => by simp
  rw [laurentCoeff, ite_eq_left h0]
  congr 1
  ext v
  simp

/-- Multiplying by the monomial `x^c` shifts Laurent coefficients by `c`. -/
theorem laurentCoeff_monomial_mul (a : σ → ℤ) (c : σ →₀ ℕ) (p : MvPolynomial σ R) :
    laurentCoeff (a + fun v => (c v : ℤ)) (monomial c 1 * p) = laurentCoeff a p := by
  unfold laurentCoeff
  by_cases ha : 0 ≤ a
  · have hac : 0 ≤ a + fun v => (c v : ℤ) := fun v => by
      have := ha v; simp only [Pi.add_apply, Pi.zero_apply] at this ⊢; omega
    rw [ite_eq_left ha, ite_eq_left hac, coeff_monomial_mul']
    have hle : c ≤ toNatExp (a + fun v => (c v : ℤ)) := fun v => by
      have := ha v; simp only [toNatExp_apply, Pi.add_apply, Pi.zero_apply] at this ⊢; omega
    rw [ite_eq_left hle, one_mul]
    congr 1
    ext v
    have := ha v
    simp only [Finsupp.coe_tsub, Pi.sub_apply, toNatExp_apply, Pi.add_apply,
      Pi.zero_apply] at this ⊢
    omega
  · rw [ite_eq_right ha]
    split_ifs with hac
    · rw [coeff_monomial_mul', ite_eq_right]
      intro hle
      apply ha
      intro v
      have h1 := hle v
      have h2 := hac v
      simp only [toNatExp_apply, Pi.add_apply, Pi.zero_apply] at h1 h2 ⊢
      omega
    · rfl

/-- The Laurent coefficients of the monomial `x^b`: `1` at `b` and `0` elsewhere. -/
theorem laurentCoeff_monomial (a : σ → ℤ) (b : σ →₀ ℕ) :
    laurentCoeff a (monomial b (1 : R)) = if a = (fun v => (b v : ℤ)) then 1 else 0 := by
  classical
  unfold laurentCoeff
  split_ifs with ha hab hab
  · rw [coeff_monomial, ite_eq_left]
    ext v; simp [hab]
  · rw [coeff_monomial, ite_eq_right]
    intro he
    apply hab
    funext v
    have := ha v
    have h2 := congrArg (· v) he
    simp only [toNatExp_apply, Pi.zero_apply] at this h2
    omega
  · exact absurd (hab ▸ fun v => by simp) ha
  · rfl

end LaurentCoeff

end MvPolynomial
