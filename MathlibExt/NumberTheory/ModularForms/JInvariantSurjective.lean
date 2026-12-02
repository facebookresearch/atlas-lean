/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Elliptic.JInvariantDeterminesHomothety
public import MathlibExt.NumberTheory.ModularForms.LevelNAlgebra
public import MathlibExt.NumberTheory.ModularForms.ModularPolynomial.JExpansion
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.NumberTheory.Modular
import MathlibExt.NumberTheory.ModularForms.FrickeFunctions.LevelOneHauptmodul
import MathlibExt.NumberTheory.ModularForms.LevelNStructure
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The $j$-function is surjective

For $\tau$ in the upper half-plane $\mathbb{H}$ let $j(\tau)$ be the $j$-invariant
`PeriodPair.jInvariant` of the lattice $\mathbb{Z} + \mathbb{Z}\tau$ (the period pair
`PeriodPair.ofTau τ`). This file proves that $j \colon \mathbb{H} \to \mathbb{C}$ is surjective
(`PeriodPair.surjective_jInvariant_ofTau`), and that every value is taken on the fundamental
domain `ModularGroup.fd` (`WLight.jFunction_image_fd`).

## Main results

* `PeriodPair.g₂_ofTau`, `PeriodPair.g₃_ofTau`: $g_2(\tau) = \frac{4}{3}\pi^4 E_4(\tau)$ and
  $g_3(\tau) = \frac{8}{27}\pi^6 E_6(\tau)$ for the normalised Eisenstein series
  `ModularForm.E₄`, `ModularForm.E₆`.
* `PeriodPair.jInvariant_ofTau_eq_jFunction`: $j([1, \tau]) = E_4(\tau)^3 / \Delta(\tau)$, the
  level-one $j$-function `WLight.jFunction`.
* `WLight.mdifferentiable_jFunction`, `PeriodPair.mdifferentiable_jInvariant_ofTau`: the
  $j$-function is holomorphic on $\mathbb{H}$.
* `WLight.tendsto_norm_jFunction_atImInfty`: $|j(\tau)| \to \infty$ as
  $\operatorname{Im}\tau \to \infty$, uniformly in $\operatorname{Re}\tau$.
* `WLight.isOpen_range_jFunction`, `WLight.isClosed_range_jFunction`: the image is open and
  closed.
* `WLight.surjective_jFunction`, `PeriodPair.surjective_jInvariant_ofTau`,
  `WLight.jFunction_image_fd`: surjectivity.
* `WLight.jFunction_eq_iff`, `WLight.exists_eq_smul_of_jFunction_eq`: `j(τ) = j(τ')` exactly when
  `τ' = γτ` for some `γ ∈ SL₂(ℤ)`; `WLight.bijective_jFunctionOrbit`: `j` induces a bijection
  `SL₂(ℤ) \ ℍ → ℂ` (`WLight.jFunctionOrbit`).

## Proof

Summing over $\mathbb{Z}^2$, $G_k([1, \tau]) = 2\zeta(k) E_k(\tau)$ for the weights $k = 4$ and
$k = 6$ (`tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries`, which needs $k \geq 3$), which
with $\zeta(4) = \pi^4/90$ and $\zeta(6) = \pi^6/945$ identifies $j([1,\tau])$ with
$E_4^3/\Delta$. The surjectivity of $E_4^3/\Delta$ is the surjectivity component of
`ModularForm.levelOne_hauptmodul_package`; it is transported to the lattice $j$-invariant through
this identification, and to the fundamental domain by `ModularGroup.exists_smul_mem_fd`. Its
holomorphy is `WLight.mdifferentiable_of_mem_levelNAlgebra`. Since $E_4 \to 1$ and
$\Delta \to 0$ at $i\infty$, $|j| \to \infty$.

## References

* Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Spring 2022, Lecture 15:
  Definition 15.7 and Theorem 15.8 (p. 5), Theorem 15.11 and its proof (pp. 7–8).
* J. S. Milne, *Elliptic Curves*, 2nd ed., World Scientific, 2021 (author's version):
  Chapter III, Theorem 3.10 and its proof (p. 96), which defers the surjectivity of
  $j \colon \mathbb{H} \to \mathbb{C}$ to Chapter V, §2, Proposition 2.2 (p. 183).
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology UpperHalfPlane EisensteinSeries
open scoped Manifold MatrixGroups

namespace PeriodPair

/-- **The lattice sums of `(1, τ)` as Eisenstein sums.** For $\tau$ in the upper half-plane and
$k \in \mathbb{N}$, the lattice sum $G_k = \sum_{\omega} \omega^{-k}$ of the period pair
$(1, \tau)$ (`PeriodPair.G`, a `tsum` over the lattice) equals
$\sum_{v \in \mathbb{Z}^2} (v_0 \tau + v_1)^{-k}$ (`EisensteinSeries.eisSummand`, a `tsum` over
`Fin 2 → ℤ`; for $k \geq 1$ the term at $v = 0$ is $0$ in both sums, and for $k = 0$ it is $1$
in both). This is `PeriodPair.G_ofTau_eq_tsum`
written with `EisensteinSeries.eisSummand`.

Source: Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Spring 2022,
Lecture 15, proof of Theorem 15.8, p. 5 (the series for $g_2(\tau)$ and $g_3(\tau)$ over
$(m, n) \ne (0, 0)$). -/
theorem G_ofTau_eq_tsum_eisSummand (τ : ℍ) (k : ℕ) :
    (ofTau τ τ.im_pos.ne').G k = ∑' v : Fin 2 → ℤ, eisSummand k v τ := by
  rw [G_ofTau_eq_tsum]
  congr 1
  funext v
  simp [eisSummand, zpow_neg]

private theorem bernoulli_six : bernoulli 6 = 1 / 42 := by
  have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_def]
  norm_num [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two,
    bernoulli'_three, bernoulli'_four, h5, Nat.choose]

private theorem riemannZeta_six : riemannZeta 6 = (Real.pi : ℂ) ^ 6 / 945 := by
  have h := riemannZeta_two_mul_nat (k := 3) (by norm_num)
  rw [show (2 : ℂ) * ((3 : ℕ) : ℂ) = 6 by norm_num, bernoulli_six] at h
  rw [h]
  norm_num [Nat.factorial]
  ring

/-- **$g_2(\tau) = \frac{4}{3}\pi^4 E_4(\tau)$.** For $\tau$ in the upper half-plane, the invariant
$g_2 = 60 G_4$ of the period pair $(1, \tau)$ equals $\frac{4}{3}\pi^4 E_4(\tau)$, where
`ModularForm.E₄` is the Eisenstein series normalised to have constant term $1$.

Source: J. S. Milne, *Elliptic Curves*, 2nd ed., World Scientific, 2021 (author's version),
Chapter V, §2, p. 183: $g_4(z) = 60 G_4(z)$ and the expansion (42) of $G_{2k}(z)$ with constant
term $2\zeta(2k)$; here this is `tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries` with
$\zeta(4) = \pi^4/90$ (Milne's $g_4$ is the $g_2$ here). -/
theorem g₂_ofTau (τ : ℍ) :
    (ofTau τ τ.im_pos.ne').g₂ = 4 / 3 * (Real.pi : ℂ) ^ 4 * ModularForm.E₄ τ := by
  rw [g₂, G_ofTau_eq_tsum_eisSummand, tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries
    (by norm_num), show ModularForm.E₄ τ = 1 / 2 * eisensteinSeries 0 4 τ from rfl]
  push_cast
  rw [riemannZeta_four]
  ring

/-- **$g_3(\tau) = \frac{8}{27}\pi^6 E_6(\tau)$.** For $\tau$ in the upper half-plane, the
invariant $g_3 = 140 G_6$ of the period pair $(1, \tau)$ equals $\frac{8}{27}\pi^6 E_6(\tau)$,
where `ModularForm.E₆` is the Eisenstein series normalised to have constant term $1$.

Source: J. S. Milne, *Elliptic Curves*, 2nd ed., World Scientific, 2021 (author's version),
Chapter V, §2, p. 183: $g_6(z) = 140 G_6(z)$ and the expansion (42) of $G_{2k}(z)$; here with
$\zeta(6) = \pi^6/945$ (Milne's $g_6$ is the $g_3$ here). -/
theorem g₃_ofTau (τ : ℍ) :
    (ofTau τ τ.im_pos.ne').g₃ = 8 / 27 * (Real.pi : ℂ) ^ 6 * ModularForm.E₆ τ := by
  rw [g₃, G_ofTau_eq_tsum_eisSummand, tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries
    (by norm_num), show ModularForm.E₆ τ = 1 / 2 * eisensteinSeries 0 6 τ from rfl]
  push_cast
  rw [riemannZeta_six]
  ring

/-- **The discriminant of `(1, τ)`.** For $\tau$ in the upper half-plane,
$g_2(\tau)^3 - 27 g_3(\tau)^2 = 4096\,\pi^{12} \Delta(\tau)$, where `ModularForm.discriminant` is
the normalised discriminant $\Delta = \eta^{24} = (E_4^3 - E_6^2)/1728$.

Source: J. S. Milne, *Elliptic Curves*, 2nd ed., World Scientific, 2021 (author's version),
Chapter V, §2, p. 183, expansion (43) of $\Delta$, whose leading coefficient is $(2\pi)^{12}$.
This is `PeriodPair.discriminant_ofTau_eq_eta` with $\Delta = \eta^{24}$ and
$(2\pi)^{12} = 4096\,\pi^{12}$. -/
theorem discriminant_ofTau (τ : ℍ) :
    (ofTau τ τ.im_pos.ne').g₂ ^ 3 - 27 * (ofTau τ τ.im_pos.ne').g₃ ^ 2 =
      4096 * (Real.pi : ℂ) ^ 12 * ModularForm.discriminant τ := by
  rw [discriminant_ofTau_eq_eta, ModularForm.discriminant]
  ring

/-- **The $j$-invariant of `(1, τ)` is the modular $j$-function.** For $\tau$ in the upper
half-plane, $j([1, \tau]) = 1728\, g_2^3/(g_2^3 - 27 g_3^2)$ (`PeriodPair.jInvariant`) equals
$E_4(\tau)^3 / \Delta(\tau)$ (`WLight.jFunction`).

Source: J. S. Milne, *Elliptic Curves*, 2nd ed., World Scientific, 2021 (author's version),
Chapter V, §2, p. 183, the formula $j(z) = 1728 g_4(z)^3/\Delta$ and the expansions (42)–(44);
Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Spring 2022, Lecture 15,
Definition 15.7, p. 5. -/
theorem jInvariant_ofTau_eq_jFunction (τ : ℍ) :
    (ofTau τ τ.im_pos.ne').jInvariant = WLight.jFunction τ := by
  have hΔ := ModularForm.discriminant_ne_zero τ
  rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq] at hΔ
  have hab : ModularForm.E₄ τ ^ 3 - ModularForm.E₆ τ ^ 2 ≠ 0 := by
    intro h; rw [h, zero_div] at hΔ; exact hΔ rfl
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [jInvariant, g₂_ofTau, g₃_ofTau, WLight.jFunction_apply,
    ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  have hden : (4 / 3 * (Real.pi : ℂ) ^ 4 * ModularForm.E₄ τ) ^ 3 -
      27 * (8 / 27 * (Real.pi : ℂ) ^ 6 * ModularForm.E₆ τ) ^ 2 =
      64 / 27 * (Real.pi : ℂ) ^ 12 * (ModularForm.E₄ τ ^ 3 - ModularForm.E₆ τ ^ 2) := by ring
  rw [hden]
  field_simp
  ring

/-- The function `τ ↦ j([1, τ])` on the upper half-plane is `WLight.jFunction`. -/
theorem jInvariant_ofTau_eq_jFunction' :
    (fun τ : ℍ ↦ (ofTau τ τ.im_pos.ne').jInvariant) = WLight.jFunction :=
  funext jInvariant_ofTau_eq_jFunction

/-- **$g_2(\tau) \to \frac{4}{3}\pi^4$ as $\operatorname{Im}\tau \to \infty$.** The invariant
$g_2$ of the period pair $(1, \tau)$ tends to $\frac{4}{3}\pi^4 = 120\,\zeta(4)$ along
`UpperHalfPlane.atImInfty`, that is as $\operatorname{Im}\tau \to \infty$ uniformly in
$\operatorname{Re}\tau$.

Source: Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Spring 2022,
Lecture 15, proof of Theorem 15.11, p. 7: "$\lim_{\operatorname{im}\tau\to\infty} g_2(\tau) =
120\zeta(4) = 4\pi^4/3$". -/
theorem tendsto_g₂_ofTau_atImInfty :
    Tendsto (fun τ : ℍ ↦ (ofTau τ τ.im_pos.ne').g₂) atImInfty
      (𝓝 (4 / 3 * (Real.pi : ℂ) ^ 4)) := by
  simp_rw [g₂_ofTau]
  simpa using (EisensteinSeries.tendsto_E_atImInfty (k := 4)).const_mul
    (4 / 3 * (Real.pi : ℂ) ^ 4)

/-- **$g_3(\tau) \to \frac{8}{27}\pi^6$ as $\operatorname{Im}\tau \to \infty$.** The invariant
$g_3$ of the period pair $(1, \tau)$ tends to $\frac{8}{27}\pi^6 = 280\,\zeta(6)$ along
`UpperHalfPlane.atImInfty`.

Source: Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Spring 2022,
Lecture 15, proof of Theorem 15.11, p. 8: "$\lim_{\operatorname{im}\tau\to\infty} g_3(\tau) =
280\zeta(6) = 8\pi^6/27$". -/
theorem tendsto_g₃_ofTau_atImInfty :
    Tendsto (fun τ : ℍ ↦ (ofTau τ τ.im_pos.ne').g₃) atImInfty
      (𝓝 (8 / 27 * (Real.pi : ℂ) ^ 6)) := by
  simp_rw [g₃_ofTau]
  simpa using (EisensteinSeries.tendsto_E_atImInfty (k := 6)).const_mul
    (8 / 27 * (Real.pi : ℂ) ^ 6)

/-- **$\Delta(\tau) \to 0$ as $\operatorname{Im}\tau \to \infty$.** The discriminant
$g_2^3 - 27 g_3^2$ of the period pair $(1, \tau)$ tends to $0$ along `UpperHalfPlane.atImInfty`.

Source: Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Spring 2022,
Lecture 15, proof of Theorem 15.11, p. 8: "$\lim_{\operatorname{im}\tau\to\infty} \Delta(\tau) =
0$". -/
theorem tendsto_discriminant_ofTau_atImInfty :
    Tendsto (fun τ : ℍ ↦ (ofTau τ τ.im_pos.ne').g₂ ^ 3 - 27 * (ofTau τ τ.im_pos.ne').g₃ ^ 2)
      atImInfty (𝓝 0) := by
  simp_rw [discriminant_ofTau]
  simpa using ModularForm.discriminant_isZeroAtImInfty.const_mul (4096 * (Real.pi : ℂ) ^ 12)

end PeriodPair

namespace WLight

/-- **The $j$-function is holomorphic on $\mathbb{H}$.** `WLight.jFunction` $= E_4^3/\Delta$ is
complex-differentiable on the upper half-plane (as a map of complex manifolds).

Source: Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Spring 2022,
Lecture 15, Theorem 15.8, p. 5 ("The j-function is holomorphic on H"). Here this is
`WLight.mdifferentiable_of_mem_levelNAlgebra` for `WLight.jFunction_mem_levelNAlgebra 1`, not the
locally uniform convergence of the series for $g_2$, $g_3$. -/
theorem mdifferentiable_jFunction : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) jFunction :=
  mdifferentiable_of_mem_levelNAlgebra (N := 1) (jFunction_mem_levelNAlgebra 1)

/-- **The $j$-function as an analytic function on $\{\operatorname{Im} z > 0\} \subseteq
\mathbb{C}$.** `WLight.jFunction ∘ UpperHalfPlane.ofComplex` is analytic at every point of the
open upper half-plane in $\mathbb{C}$.

Source: Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Spring 2022,
Lecture 15, Theorem 15.8, p. 5. -/
theorem analyticOnNhd_jFunction_comp_ofComplex :
    AnalyticOnNhd ℂ (jFunction ∘ ofComplex) {z : ℂ | 0 < z.im} :=
  (UpperHalfPlane.mdifferentiable_iff.mp mdifferentiable_jFunction).analyticOnNhd
    (isOpen_lt continuous_const Complex.continuous_im)

/-- The $j$-function is continuous on the upper half-plane. -/
theorem continuous_jFunction : Continuous jFunction :=
  mdifferentiable_jFunction.continuous

/-- **$|j(\tau)| \to \infty$ as $\operatorname{Im}\tau \to \infty$.** The modulus of
`WLight.jFunction` tends to $+\infty$ along `UpperHalfPlane.atImInfty`, that is: for every $M$
there is $A$ with $|j(\tau)| > M$ whenever $\operatorname{Im}\tau \geq A$, uniformly in
$\operatorname{Re}\tau$.

Source: Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Spring 2022,
Lecture 15, proof of Theorem 15.11, p. 8: $j(\tau)$ is unbounded as
$\operatorname{im}\tau \to \infty$, since $g_2(\tau)^3$ tends to a nonzero limit and the lattice
discriminant $\Delta(\tau)$ tends to $0$ (with $j = 1728\, g_2^3/\Delta$ for the lattice
discriminant). Here from $E_4 \to 1$ and $\Delta \to 0$, $\Delta \neq 0$. -/
theorem tendsto_norm_jFunction_atImInfty :
    Tendsto (fun τ ↦ ‖jFunction τ‖) atImInfty atTop := by
  have hE : Tendsto (fun τ ↦ ‖ModularForm.E₄ τ‖ ^ 3) atImInfty (𝓝 1) := by
    have := (EisensteinSeries.tendsto_E_atImInfty (k := 4)).norm.pow 3
    simpa using this
  have hΔ : Tendsto (fun τ ↦ ‖ModularForm.discriminant τ‖) atImInfty (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun τ ↦ ?_⟩
    · simpa using ModularForm.discriminant_isZeroAtImInfty.norm
    · exact norm_pos_iff.mpr (ModularForm.discriminant_ne_zero τ)
  have := hE.pos_mul_atTop one_pos (tendsto_inv_nhdsGT_zero.comp hΔ)
  refine this.congr fun τ ↦ ?_
  simp [jFunction_apply, div_eq_mul_inv]

/-- **The $j$-function is surjective.** Every complex number is a value $j(\tau) = E_4(\tau)^3 /
\Delta(\tau)$ of `WLight.jFunction` at some $\tau$ in the upper half-plane. This is the
surjectivity component of `ModularForm.levelOne_hauptmodul_package`.

Source: Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Spring 2022,
Lecture 15, Theorem 15.11 and its proof, pp. 7–8 (the surjectivity part: "j(H) = C");
J. S. Milne, *Elliptic Curves*, 2nd ed., World Scientific, 2021 (author's version), Chapter III,
proof of Theorem 3.10, p. 96 ("we shall show that j : H → C is surjective"), proved in Chapter V,
§2, Proposition 2.2, p. 183. -/
theorem surjective_jFunction : Function.Surjective jFunction :=
  ModularForm.levelOne_hauptmodul_package.2.2.1

/-- **The image of the $j$-function is open.** `Set.range WLight.jFunction` is an open subset of
$\mathbb{C}$.

Source: Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Spring 2022,
Lecture 15, proof of Theorem 15.11, p. 8 ("The open mapping theorem implies that j(H) is an open
subset of C"). -/
theorem isOpen_range_jFunction : IsOpen (Set.range jFunction) := by
  rw [Set.range_eq_univ.mpr surjective_jFunction]
  exact isOpen_univ

/-- **The image of the $j$-function is closed.** `Set.range WLight.jFunction` is a closed subset
of $\mathbb{C}$.

Source: Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Spring 2022,
Lecture 15, proof of Theorem 15.11, p. 8 ("We claim that j(H) is also a closed subset of C"). -/
theorem isClosed_range_jFunction : IsClosed (Set.range jFunction) := by
  rw [Set.range_eq_univ.mpr surjective_jFunction]
  exact isClosed_univ

/-- **Every value of $j$ is taken on the fundamental domain.** The image of the fundamental
domain `ModularGroup.fd` $= \{\tau : |\tau| \geq 1, |\operatorname{Re}\tau| \leq 1/2\}$ under
`WLight.jFunction` is all of $\mathbb{C}$.

Source: Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Spring 2022,
Lecture 15, Theorem 15.11, pp. 7–8 (the surjectivity of $j$ restricted to $F$; `ModularGroup.fd`
is the closed domain, and the injectivity modulo $\mathrm{SL}_2(\mathbb{Z})$ is
`WLight.jFunction_eq_iff`). -/
theorem jFunction_image_fd : jFunction '' ModularGroup.fd = Set.univ := by
  refine Set.eq_univ_of_forall fun w ↦ ?_
  obtain ⟨τ, rfl⟩ := surjective_jFunction w
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd τ
  exact ⟨g • τ, hg, ModularCurve.E4_cube_div_discriminant_smul g τ⟩

/-- **The $j$-function separates the orbits of $\mathrm{SL}_2(\mathbb{Z})$.** For $\tau, \tau'$
in the upper half-plane, $j(\tau) = j(\tau')$ if and only if $\tau' = \gamma\tau$ for some
$\gamma \in \mathrm{SL}_2(\mathbb{Z})$ (`WLight.jFunction` is `PeriodPair.jInvariant` of
$(1, \tau)$, and lattices with the same $j$-invariant are homothetic).

Source: Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Spring 2022,
Lecture 15, Theorem 15.11 and its proof, pp. 7–8 (the injectivity of $j$ on $F$), with
Lemma 15.9, p. 6. -/
theorem jFunction_eq_iff (τ τ' : ℍ) : jFunction τ = jFunction τ' ↔ ∃ γ : SL(2, ℤ), τ' = γ • τ := by
  rw [← PeriodPair.jInvariant_ofTau_eq_jFunction, ← PeriodPair.jInvariant_ofTau_eq_jFunction]
  exact PeriodPair.jInvariant_ofTau_eq_iff τ τ'

/-- **Injectivity of $j$ modulo $\mathrm{SL}_2(\mathbb{Z})$.** If $j(\tau) = j(\tau')$ for
$\tau, \tau'$ in the upper half-plane, then $\tau' = \gamma\tau$ for some
$\gamma \in \mathrm{SL}_2(\mathbb{Z})$.

Source: Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Spring 2022,
Lecture 15, Theorem 15.11 and its proof, pp. 7–8. -/
theorem exists_eq_smul_of_jFunction_eq {τ τ' : ℍ} (h : jFunction τ = jFunction τ') :
    ∃ γ : SL(2, ℤ), τ' = γ • τ :=
  (jFunction_eq_iff τ τ').mp h

/-- The map $\mathrm{SL}_2(\mathbb{Z}) \backslash \mathbb{H} \to \mathbb{C}$ induced by the
$j$-function (well defined by `ModularCurve.E4_cube_div_discriminant_smul`). -/
noncomputable def jFunctionOrbit : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ → ℂ :=
  Quotient.lift jFunction fun _ _ h ↦ by
    obtain ⟨γ, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    exact ModularCurve.E4_cube_div_discriminant_smul γ _

/-- **$j$ is a bijection $\mathrm{SL}_2(\mathbb{Z}) \backslash \mathbb{H} \to \mathbb{C}$.**
The map induced by `WLight.jFunction` on the orbits of $\mathrm{SL}_2(\mathbb{Z})$ is bijective.

Source: Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Spring 2022,
Lecture 15, Theorem 15.11, pp. 7–8 (the restriction of $j$ to the fundamental region $F$ is a
bijection onto $\mathbb{C}$; $F$ is a set of representatives of the orbits). -/
theorem bijective_jFunctionOrbit : Function.Bijective jFunctionOrbit := by
  refine ⟨fun x y hxy ↦ ?_, fun w ↦ ?_⟩
  · induction x using Quotient.inductionOn with | h τ => ?_
    induction y using Quotient.inductionOn with | h τ' => ?_
    obtain ⟨γ, rfl⟩ := exists_eq_smul_of_jFunction_eq hxy
    exact (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨γ, rfl⟩)).symm
  · obtain ⟨τ, rfl⟩ := surjective_jFunction w
    exact ⟨Quotient.mk _ τ, rfl⟩

end WLight

namespace PeriodPair

/-- **The $j$-invariant of `(1, τ)` is holomorphic in $\tau$.** The function
$\tau \mapsto j([1, \tau])$ (`PeriodPair.jInvariant` of `PeriodPair.ofTau τ`) is
complex-differentiable on the upper half-plane.

Source: Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Spring 2022,
Lecture 15, Theorem 15.8, p. 5. -/
theorem mdifferentiable_jInvariant_ofTau :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun τ : ℍ ↦ (ofTau τ τ.im_pos.ne').jInvariant := by
  rw [jInvariant_ofTau_eq_jFunction']
  exact WLight.mdifferentiable_jFunction

/-- **$|j([1,\tau])| \to \infty$ as $\operatorname{Im}\tau \to \infty$**, uniformly in
$\operatorname{Re}\tau$ (along `UpperHalfPlane.atImInfty`).

Source: Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Spring 2022,
Lecture 15, proof of Theorem 15.11, p. 8. -/
theorem tendsto_norm_jInvariant_ofTau_atImInfty :
    Tendsto (fun τ : ℍ ↦ ‖(ofTau τ τ.im_pos.ne').jInvariant‖) atImInfty atTop := by
  simpa [jInvariant_ofTau_eq_jFunction] using WLight.tendsto_norm_jFunction_atImInfty

/-- **The $j$-invariant is surjective on the upper half-plane.** For every $w \in \mathbb{C}$
there is $\tau$ in the upper half-plane such that the lattice $\mathbb{Z} + \mathbb{Z}\tau$ (the
period pair `PeriodPair.ofTau τ`) has $j$-invariant $w$.

Source: Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Spring 2022,
Lecture 15, Theorem 15.11 and its proof, pp. 7–8 (the surjectivity part); J. S. Milne,
*Elliptic Curves*, 2nd ed., World Scientific, 2021 (author's version), Chapter III, proof of
Theorem 3.10, p. 96, with Chapter V, §2, Proposition 2.2, p. 183. -/
theorem surjective_jInvariant_ofTau :
    Function.Surjective fun τ : ℍ ↦ (ofTau τ τ.im_pos.ne').jInvariant := by
  rw [jInvariant_ofTau_eq_jFunction']
  exact WLight.surjective_jFunction

/-- **Every value of $j$ on lattices is taken on the fundamental domain.** For every
$w \in \mathbb{C}$ there is $\tau \in$ `ModularGroup.fd` with $j([1, \tau]) = w$.

Source: Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Spring 2022,
Lecture 15, Theorem 15.11, pp. 7–8 (the surjectivity part). -/
theorem exists_mem_fd_jInvariant_ofTau_eq (w : ℂ) :
    ∃ τ ∈ ModularGroup.fd, (ofTau τ τ.im_pos.ne').jInvariant = w := by
  have : w ∈ WLight.jFunction '' ModularGroup.fd := by
    rw [WLight.jFunction_image_fd]; trivial
  obtain ⟨τ, hτ, rfl⟩ := this
  exact ⟨τ, hτ, jInvariant_ofTau_eq_jFunction τ⟩

end PeriodPair
