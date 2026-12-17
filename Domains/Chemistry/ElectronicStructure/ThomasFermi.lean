/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Domains.Chemistry.ElectronicStructure.CoulombSystems

/-!
# Thomas–Fermi and Thomas–Fermi–von Weizsäcker energies

The Thomas–Fermi functional of an electron density $\rho \ge 0$ on $\mathbb R^3$ in the field
of clamped point nuclei, its infima at a fixed or at a bounded number of electrons, and the
Thomas–Fermi–von Weizsäcker functional, in Hartree atomic units with $q$ spin states.

## Conventions

The integral of a function that is not integrable is $0$, the infimum of a set of reals that is
empty or not bounded below is $0$, $t^{5/3}$ and $t^{2/3}$ are real powers, and division by
$0$ gives $0$. The spin number $q$ is a natural number, and $q = 0$ makes the Thomas–Fermi
constant $\frac3{10}(6\pi^2/0)^{2/3} = 0$.

## References

* J. P. Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of Mathematics 158
  (2003), 509–576, §1, Remark 1.3, and §4, Definition 4.1; numbers from
  arXiv:math-ph/0012026v3.
-/

@[expose] public section

noncomputable section

namespace Domains.Chemistry.ElectronicStructure

open MeasureTheory

/-- The Thomas–Fermi constant $\gamma_q = \frac3{10}\big(6\pi^2/q\big)^{2/3}$ for $q$ spin
states and kinetic energy $-\frac12\Delta$; for $q = 2$ it is
$\frac3{10}(3\pi^2)^{2/3}$.

Source: J. P. Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of Mathematics
158 (2003), 509–576, §1, Remark 1.3, Eq. (8), the case $q = 2$;
https://doi.org/10.4007/annals.2003.158.509. The source does not state the case $q \neq 2$. -/
def thomasFermiConstant (q : ℕ) : ℝ :=
  (3 / 10) * (6 * Real.pi ^ 2 / q) ^ (2 / 3 : ℝ)

/-- A real function $\rho$ on $\mathbb R^3$ is an admissible Thomas–Fermi density: $\rho \ge 0$
everywhere, and $\rho$ and $\rho^{5/3}$ are integrable.

Source: J. P. Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of
Mathematics 158 (2003), 509–576, §4, Definition 4.1;
https://doi.org/10.4007/annals.2003.158.509. -/
def IsTFDensity (ρ : PhysicalSpace → ℝ) : Prop :=
  (∀ x, 0 ≤ ρ x) ∧ Integrable ρ ∧ Integrable (fun x => ρ x ^ (5 / 3 : ℝ))

/-- The Thomas–Fermi functional of a density $\rho$ for $q$ spin states and nuclei with charges
$Z_k$ at positions $R_k$, nuclear repulsion included:

$$\mathcal E^{\mathrm{TF}}(\rho) = \gamma_q\int\rho^{5/3} - \int V\rho + D(\rho, \rho) + U,$$

with $V(x) = \sum_k Z_k/|x - R_k|$, the direct Coulomb energy $D$ and
$U = \sum_{k<l} Z_kZ_l/|R_k - R_l|$.

Source: J. P. Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of Mathematics
158 (2003), 509–576, §4, Definition 4.1, with $q = 2$ and without $U$;
https://doi.org/10.4007/annals.2003.158.509. The source does not state the case $q \neq 2$ or
the nuclear repulsion. Several nuclei: E. H. Lieb and B. Simon, *The Thomas-Fermi theory of
atoms, molecules and solids*, Advances in Mathematics 23 (1977), 22–116, as cited in J. P.
Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of Mathematics 158 (2003),
509–576, §4, first paragraph, reference [17] (not read; unverified). -/
def thomasFermiFunctional (q : ℕ) {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace)
    (ρ : PhysicalSpace → ℝ) : ℝ :=
  thomasFermiConstant q * (∫ x, ρ x ^ (5 / 3 : ℝ)) - (∫ x, nuclearPotential Z R x * ρ x) +
    directCoulombEnergy ρ ρ + nuclearRepulsion Z R

/-- The Thomas–Fermi energy $E^{\mathrm{TF}}(\lambda; Z_k, R_k)$ with $\lambda$ electrons: the
infimum of the Thomas–Fermi functional over admissible densities $\rho$ with
$\int\rho = \lambda$.

Source: E. H. Lieb and B. Simon, *The Thomas-Fermi theory of atoms, molecules and solids*,
Advances in Mathematics 23 (1977), 22–116, as cited in J. P. Solovej, *The ionization conjecture
in Hartree–Fock theory*, Annals of Mathematics 158 (2003), 509–576, §4, first paragraph,
reference [17] (not read; unverified). -/
def thomasFermiEnergy (q : ℕ) {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace) (lam : ℝ) : ℝ :=
  sInf {E : ℝ | ∃ ρ, IsTFDensity ρ ∧ ∫ x, ρ x = lam ∧ E = thomasFermiFunctional q Z R ρ}

/-- The Thomas–Fermi energy with at most $\lambda$ electrons: the infimum of the Thomas–Fermi
functional over admissible densities $\rho$ with $\int\rho \le \lambda$.

Source: J. P. Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of
Mathematics 158 (2003), 509–576, §4, Theorem 4.2, Eq. (31), with $q = 2$ and without $U$;
https://doi.org/10.4007/annals.2003.158.509. -/
def relaxedThomasFermiEnergy (q : ℕ) {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace)
    (lam : ℝ) : ℝ :=
  sInf {E : ℝ | ∃ ρ, IsTFDensity ρ ∧ ∫ x, ρ x ≤ lam ∧ E = thomasFermiFunctional q Z R ρ}

/-- The neutral Thomas–Fermi energy $E^{\mathrm{TF}}(Z_1, \dots, Z_K; R_1, \dots, R_K)$: the
Thomas–Fermi energy with $\lambda = \sum_k Z_k$ electrons.

Source: E. H. Lieb and B. Simon, *The Thomas-Fermi theory of atoms, molecules and solids*,
Advances in Mathematics 23 (1977), 22–116, as cited in J. P. Solovej, *The ionization conjecture
in Hartree–Fock theory*, Annals of Mathematics 158 (2003), 509–576, §4, first paragraph,
reference [17] (not read; unverified). -/
def neutralTFEnergy (q : ℕ) {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace) : ℝ :=
  thomasFermiEnergy q Z R (∑ k, Z k)

/-- The neutral atomic Thomas–Fermi energy $e(Z)$: the neutral Thomas–Fermi energy of one
nucleus of charge $Z$ at the origin.

Source: J. P. Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of
Mathematics 158 (2003), 509–576, §1, Remark 1.3, Eqs. (8)–(9), the case $q = 2$;
https://doi.org/10.4007/annals.2003.158.509. -/
def atomicTFEnergy (q : ℕ) (Z : ℝ) : ℝ :=
  neutralTFEnergy q (fun _ : Fin 1 => Z) (fun _ => 0)

/-- The pair $(u, g)$ is an admissible von Weizsäcker amplitude: $u \ge 0$ everywhere, and $u$,
viewed as a complex function, has the weak derivatives $g_a$ in $L^2$ along the coordinate
directions $e_a$ of $\mathbb R^3$. The density is $\rho = u^2$.

Source: R. Benguria, H. Brezis and E. H. Lieb, *The Thomas-Fermi-von Weizsäcker theory of atoms
and molecules*, Communications in Mathematical Physics 79 (1981), 167–180, abstract;
https://doi.org/10.1007/bf01942059. The abstract names the Thomas–Fermi–von Weizsäcker energy
functional but does not state its domain. -/
def IsTFWAmplitude (u : PhysicalSpace → ℝ) (g : Fin 3 → PhysicalSpace → ℝ) : Prop :=
  (∀ x, 0 ≤ u x) ∧
    HasWeakL2Derivatives coordinateDirection (fun x => (u x : ℂ)) (fun a x => (g a x : ℂ))

/-- The Thomas–Fermi–von Weizsäcker functional of $\rho = u^2$, with von Weizsäcker constant
$A$, $q$ spin states and the weak gradient $g$ of $u$:

$$A\int\sum_a g_a^2 + \gamma_q\int\rho^{5/3} - \int V\rho + D(\rho, \rho) + U.$$

Source: R. Benguria, H. Brezis and E. H. Lieb, *The Thomas-Fermi-von Weizsäcker theory of atoms
and molecules*, Communications in Mathematical Physics 79 (1981), 167–180, abstract;
https://doi.org/10.1007/bf01942059. The abstract names the Thomas–Fermi–von Weizsäcker energy
functional but does not state its formula. -/
def tfwFunctional (q : ℕ) (A : ℝ) {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace)
    (u : PhysicalSpace → ℝ) (g : Fin 3 → PhysicalSpace → ℝ) : ℝ :=
  A * (∫ x, ∑ a, g a x ^ 2) + thomasFermiConstant q * (∫ x, (u x ^ 2) ^ (5 / 3 : ℝ)) -
    (∫ x, nuclearPotential Z R x * u x ^ 2) +
      directCoulombEnergy (fun x => u x ^ 2) (fun x => u x ^ 2) + nuclearRepulsion Z R

/-- The Thomas–Fermi–von Weizsäcker energy $E^{\mathrm{TFW}}(\lambda)$: the infimum of the
functional above over admissible amplitudes $(u, g)$ with $\int u^2 = \lambda$.

Source: R. Benguria, H. Brezis and E. H. Lieb, *The Thomas-Fermi-von Weizsäcker theory of atoms
and molecules*, Communications in Mathematical Physics 79 (1981), 167–180, abstract (minimizers
of the Thomas–Fermi–von Weizsäcker energy functional); https://doi.org/10.1007/bf01942059. -/
def tfwEnergy (q : ℕ) (A : ℝ) {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace) (lam : ℝ) : ℝ :=
  sInf {E : ℝ | ∃ u g, IsTFWAmplitude u g ∧ ∫ x, u x ^ 2 = lam ∧
    E = tfwFunctional q A Z R u g}

end Domains.Chemistry.ElectronicStructure
