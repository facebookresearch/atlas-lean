/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Function
public import Domains.Chemistry.ElectronicStructure.ThomasFermi

/-! # Benguria–Brezis–Lieb theorem for Thomas–Fermi–von Weizsäcker theory -/

@[expose] public section

noncomputable section

namespace WantedExt.Chemistry.ElectronicStructure

open Domains.Chemistry.ElectronicStructure

open MeasureTheory

/-- The pair $(u, g)$ minimizes the Thomas–Fermi–von Weizsäcker energy with $\lambda$ electrons:
it is an admissible amplitude with $\int u^2 = \lambda$, and its functional equals
$E^{\mathrm{TFW}}(\lambda)$.

Source: R. Benguria, H. Brezis and E. H. Lieb, *The Thomas-Fermi-von Weizsäcker theory of atoms
and molecules*, Communications in Mathematical Physics 79 (1981), 167–180, abstract (minimizers
of the Thomas–Fermi–von Weizsäcker energy functional); https://doi.org/10.1007/bf01942059. -/
def IsTFWMinimizer (q : ℕ) (A : ℝ) {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace) (lam : ℝ)
    (u : PhysicalSpace → ℝ) (g : Fin 3 → PhysicalSpace → ℝ) : Prop :=
  IsTFWAmplitude u g ∧ ∫ x, u x ^ 2 = lam ∧ tfwFunctional q A Z R u g = tfwEnergy q A Z R lam

/-- The weak Thomas–Fermi–von Weizsäcker equation
$-A\Delta u + \big(\frac53\gamma_q(u^2)^{2/3} - V + |\cdot|^{-1} * u^2 + \mu\big)u = 0$ for a
function $u$ with weak gradient $g$: for every compactly supported, continuously
differentiable real $\varphi$,

$$A\int\sum_a g_a\,\partial_a\varphi + \int\Big(\frac53\gamma_q(u^2)^{2/3} - V +
\int\frac{u(y)^2}{|\cdot - y|}\,dy + \mu\Big)u\,\varphi = 0.$$

Source: R. Benguria, H. Brezis and E. H. Lieb, *The Thomas-Fermi-von Weizsäcker theory of atoms
and molecules*, Communications in Mathematical Physics 79 (1981), 167–180, abstract (the
Thomas–Fermi–von Weizsäcker equation); https://doi.org/10.1007/bf01942059. The abstract does not
state the equation. -/
def TFWEulerLagrange (q : ℕ) (A : ℝ) {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace) (μ : ℝ)
    (u : PhysicalSpace → ℝ) (g : Fin 3 → PhysicalSpace → ℝ) : Prop :=
  ∀ φ : PhysicalSpace → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    A * (∫ x, ∑ a, g a x * fderiv ℝ φ x (coordinateDirection a)) +
      ∫ x, ((5 / 3) * thomasFermiConstant q * (u x ^ 2) ^ (2 / 3 : ℝ) - nuclearPotential Z R x +
        (∫ y, u y ^ 2 / dist x y) + μ) * u x * φ x = 0

/-- The Benguria–Brezis–Lieb theorem. Let $q \ge 1$ be the number of spin states, $A > 0$ the
von Weizsäcker constant, and $K \ge 1$ nuclei have charges $Z_k > 0$ at distinct positions
$R_k$, with $Z = \sum_k Z_k$. Then there is a real number $\lambda_c > Z$ such that:

1. for $0 < \lambda \le \lambda_c$, the energy $E^{\mathrm{TFW}}(\lambda)$ has a minimizer, the
   densities $u^2$ of any two minimizers agree almost everywhere, and for every minimizer
   $(u, g)$ there are a continuous, everywhere positive $w$ equal to $u$ almost everywhere and
   a $\mu \ge 0$ such that $w$, with the weak gradient $g$ of $u$, solves the weak
   Thomas–Fermi–von Weizsäcker equation with $\mu$;
2. for $\lambda > \lambda_c$, there is no minimizer and
   $E^{\mathrm{TFW}}(\lambda) = E^{\mathrm{TFW}}(\lambda_c)$;
3. $\lambda \mapsto E^{\mathrm{TFW}}(\lambda)$ is convex and nonincreasing on $[0, \infty)$
   and strictly decreasing on $[0, \lambda_c]$.

Here an infimum of a set of reals that is empty or not bounded below, an integral of a function
that is not integrable, and a quotient by $0$ are $0$.

Source: R. Benguria, H. Brezis and E. H. Lieb, *The Thomas-Fermi-von Weizsäcker theory of atoms
and molecules*, Communications in Mathematical Physics 79 (1981), 167–180, abstract (existence
and uniqueness of solutions of the Thomas–Fermi–von Weizsäcker equation, which minimize the
functional); https://doi.org/10.1007/bf01942059. Finiteness of the critical electron number: R.
Benguria and E. H. Lieb, *The most negative ion in the Thomas-Fermi-von Weizsäcker theory of
atoms and molecules*, Journal of Physics B 18 (1985), 1045–1059, abstract (a molecule binds at
most its total nuclear charge plus its number of nuclei);
https://doi.org/10.1088/0022-3700/18/6/006. The abstracts do not state $\lambda_c > Z$, the
regularity and sign of minimizers, part 2 or part 3. -/
public theorem_wanted benguria_brezis_lieb_tfw (q : ℕ) (hq : 1 ≤ q) (A : ℝ) (hA : 0 < A)
    (K : ℕ) (hK : 1 ≤ K) (Z : Fin K → ℝ) (hZ : ∀ k, 0 < Z k) (R : Fin K → PhysicalSpace)
    (hR : Function.Injective R) :
    ∃ lamc : ℝ, ∑ k, Z k < lamc ∧
      (∀ lam : ℝ, 0 < lam → lam ≤ lamc →
        (∃ u g, IsTFWMinimizer q A Z R lam u g) ∧
        (∀ u₁ g₁ u₂ g₂, IsTFWMinimizer q A Z R lam u₁ g₁ → IsTFWMinimizer q A Z R lam u₂ g₂ →
          (fun x => u₁ x ^ 2) =ᵐ[volume] fun x => u₂ x ^ 2) ∧
        ∀ u g, IsTFWMinimizer q A Z R lam u g →
          ∃ w : PhysicalSpace → ℝ, Continuous w ∧ u =ᵐ[volume] w ∧ (∀ x, 0 < w x) ∧
            ∃ μ : ℝ, 0 ≤ μ ∧ TFWEulerLagrange q A Z R μ w g) ∧
      (∀ lam : ℝ, lamc < lam →
        (¬ ∃ u g, IsTFWMinimizer q A Z R lam u g) ∧
          tfwEnergy q A Z R lam = tfwEnergy q A Z R lamc) ∧
      ConvexOn ℝ (Set.Ici 0) (tfwEnergy q A Z R) ∧ AntitoneOn (tfwEnergy q A Z R) (Set.Ici 0) ∧
      StrictAntiOn (tfwEnergy q A Z R) (Set.Icc 0 lamc)

end WantedExt.Chemistry.ElectronicStructure
