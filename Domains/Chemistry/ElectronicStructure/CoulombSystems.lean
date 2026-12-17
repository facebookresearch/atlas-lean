/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Coulomb systems of electrons and clamped nuclei

Electrons in $\mathbb R^3$ with $q$ spin states move in the field of $K$ point nuclei with
charges $Z_1, \dots, Z_K$ at fixed positions $R_1, \dots, R_K$. Energies are in Hartree atomic
units, so the kinetic energy of one electron is $-\frac12\Delta$. The ground-state energy of
$N$ electrons is the infimum of the energy over normalized antisymmetric wavefunctions with
square-integrable weak first derivatives.

## Conventions

* An $N$-electron wavefunction is a complex function $\Psi(s, x)$ of spins
  $s = (s_1, \dots, s_N)$, each in a set of $q$ spin values, and positions
  $x = (x_1, \dots, x_N) \in (\mathbb R^3)^N$, which carries Lebesgue measure. Electrons, spin
  values and coordinates are numbered from $0$.
* Weak derivatives are tested against compactly supported, continuously differentiable real
  functions.
* The integral of a function that is not integrable is $0$, the infimum of a set of reals that
  is empty or not bounded below is $0$, and division by $0$ gives $0$, so that $1/|x - y|$ is
  $0$ at $x = y$.

## References

* J. P. Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of Mathematics 158
  (2003), 509–576, §3, Eqs. (25)–(27); numbers from arXiv:math-ph/0012026v3.
* M. Lewin, E. H. Lieb and R. Seiringer, *Universal Functionals in Density Functional Theory*,
  in *Density Functional Theory*, Springer (2023), 115–182, §2.1, Eqs. (2)–(3); numbers from
  arXiv:1912.10424v4.
-/

@[expose] public section

noncomputable section

namespace Domains.Chemistry.ElectronicStructure

open MeasureTheory

/-- Physical space $\mathbb R^3$, with its Euclidean distance and Lebesgue measure.

Source: derived here. -/
abbrev PhysicalSpace : Type := EuclideanSpace ℝ (Fin 3)

/-- The standard unit vector $e_a$ of $\mathbb R^3$, for $a \in \{0, 1, 2\}$.

Source: derived here. -/
def coordinateDirection (a : Fin 3) : PhysicalSpace := EuclideanSpace.single a 1

/-- For an electron $i \in \{0, \dots, N - 1\}$ and a coordinate $a \in \{0, 1, 2\}$, the unit
vector of $(\mathbb R^3)^N$ whose $i$-th component is $e_a$ and whose other components are $0$.

Source: derived here. -/
def electronCoordinateDirection {N : ℕ} (p : Fin N × Fin 3) : Fin N → PhysicalSpace :=
  Pi.single p.1 (coordinateDirection p.2)

/-- Let $X$ be a real normed space with a measure, $(e_i)_{i \in I}$ vectors of $X$, and
$u, g_i : X \to \mathbb C$. Then $u$ has the weak derivatives $g_i$ along the $e_i$, in
$L^2$, when $u$ and every $g_i$ are square integrable and

$$\int_X u\,\partial_{e_i}\varphi = -\int_X g_i\,\varphi$$

for every $i \in I$ and every compactly supported, continuously differentiable
$\varphi : X \to \mathbb R$, where $\partial_{e_i}\varphi$ is the derivative of $\varphi$ in
the direction $e_i$.

Source: M. Lewin, E. H. Lieb and R. Seiringer, *Universal Functionals in Density Functional
Theory*, in *Density Functional Theory*, Springer (2023), 115–182, §2.1, the definition of
$H^1(\mathbb R^d)$ after Eq. (4); numbers from arXiv:1912.10424v4;
https://doi.org/10.1007/978-3-031-22340-2_3. The source does not state the case of a general
space and general directions. -/
def HasWeakL2Derivatives {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasureSpace X] (e : ι → X) (u : X → ℂ) (g : ι → X → ℂ) : Prop :=
  MemLp u 2 ∧ (∀ i, MemLp (g i) 2) ∧
    ∀ φ : X → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ i,
      ∫ x, u x * ((fderiv ℝ φ x (e i) : ℝ) : ℂ) = -∫ x, g i x * ((φ x : ℝ) : ℂ)

/-- The Coulomb potential $V(x) = \sum_{k=1}^K Z_k/|x - R_k|$ of $K$ nuclei with real charges
$Z_k$ at positions $R_k \in \mathbb R^3$; the $k$-th term is $0$ at $x = R_k$.

Source: J. P. Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of Mathematics
158 (2003), 509–576, §3, Eq. (25), one nucleus at the origin;
https://doi.org/10.4007/annals.2003.158.509. Several nuclei: E. H. Lieb and B. Simon, *The
Thomas-Fermi theory of atoms, molecules and solids*, Advances in Mathematics 23 (1977), 22–116,
as cited in J. P. Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of
Mathematics 158 (2003), 509–576, §1, the sentence on Teller's no-binding theorem, reference [17]
(not read; unverified). -/
def nuclearPotential {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace) (x : PhysicalSpace) : ℝ :=
  ∑ k, Z k / dist x (R k)

/-- The repulsion $U = \sum_{1 \le k < l \le K} Z_k Z_l/|R_k - R_l|$ of $K$ nuclei with charges
$Z_k$ at positions $R_k$; a term with $R_k = R_l$ is $0$.

Source: E. H. Lieb and B. Simon, *The Thomas-Fermi theory of atoms, molecules and solids*,
Advances in Mathematics 23 (1977), 22–116, as cited in J. P. Solovej, *The ionization conjecture
in Hartree–Fock theory*, Annals of Mathematics 158 (2003), 509–576, §1, the sentence on Teller's
no-binding theorem, reference [17] (not read; unverified). -/
def nuclearRepulsion {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace) : ℝ :=
  ∑ k, ∑ l, if k < l then Z k * Z l / dist (R k) (R l) else 0

/-- The electron–electron repulsion $\sum_{0 \le i < j \le N - 1} |x_i - x_j|^{-1}$ of positions
$x_0, \dots, x_{N-1} \in \mathbb R^3$; a term with $x_i = x_j$ is $0$.

Source: J. P. Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of
Mathematics 158 (2003), 509–576, §3, Eq. (25);
https://doi.org/10.4007/annals.2003.158.509. -/
def electronRepulsion {N : ℕ} (x : Fin N → PhysicalSpace) : ℝ :=
  ∑ i, ∑ j, if i < j then (dist (x i) (x j))⁻¹ else 0

/-- The direct Coulomb energy

$$D(f, g) = \frac12 \int_{\mathbb R^3}\int_{\mathbb R^3} \frac{f(x)\,g(y)}{|x - y|}\,dy\,dx$$

of real functions $f, g$ on $\mathbb R^3$, an iterated integral.

Source: J. P. Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of
Mathematics 158 (2003), 509–576, §3, Eq. (27);
https://doi.org/10.4007/annals.2003.158.509. -/
def directCoulombEnergy (f g : PhysicalSpace → ℝ) : ℝ :=
  (1 / 2) * ∫ x, ∫ y, f x * g y / dist x y

/-- An $N$-electron wavefunction $\Psi(s, x)$ with $q$ spin values is antisymmetric:
$\Psi(s \circ \sigma, x \circ \sigma) = \operatorname{sgn}(\sigma)\,\Psi(s, x)$ for every
permutation $\sigma$ of the $N$ electrons, all spins $s$ and all positions $x$, where
$(x \circ \sigma)_i = x_{\sigma(i)}$.

Source: M. Lewin, E. H. Lieb and R. Seiringer, *Universal Functionals in Density Functional
Theory*, in *Density Functional Theory*, Springer (2023), 115–182, §2.1, the paragraph after
Eq. (3); numbers from arXiv:1912.10424v4; https://doi.org/10.1007/978-3-031-22340-2_3. -/
def IsAntisymmetric {q N : ℕ} (Ψ : (Fin N → Fin q) → (Fin N → PhysicalSpace) → ℂ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (s : Fin N → Fin q) (x : Fin N → PhysicalSpace),
    Ψ (s ∘ σ) (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * Ψ s x

/-- The pair $(\Psi, G)$ is an admissible state of $N$ electrons with $q$ spin values:
$\Psi$ is antisymmetric, for every spin configuration $s$ the function $\Psi(s, \cdot)$ on
$(\mathbb R^3)^N$ has the weak derivatives $G(s, (i, a))$ in $L^2$ along the coordinate $a$
of electron $i$, and $\sum_s \int |\Psi(s, x)|^2\,dx = 1$.

Source: M. Lewin, E. H. Lieb and R. Seiringer, *Universal Functionals in Density Functional
Theory*, in *Density Functional Theory*, Springer (2023), 115–182, §2.1, Eq. (3) and the
paragraph after it; numbers from arXiv:1912.10424v4;
https://doi.org/10.1007/978-3-031-22340-2_3. -/
def IsAdmissibleState (q N : ℕ) (Ψ : (Fin N → Fin q) → (Fin N → PhysicalSpace) → ℂ)
    (G : (Fin N → Fin q) → (Fin N × Fin 3) → (Fin N → PhysicalSpace) → ℂ) : Prop :=
  IsAntisymmetric Ψ ∧ (∀ s, HasWeakL2Derivatives electronCoordinateDirection (Ψ s) (G s)) ∧
    ∑ s, ∫ x, ‖Ψ s x‖ ^ 2 = 1

/-- The energy of an $N$-electron wavefunction $\Psi$ with weak derivatives $G$ in a one-body
potential $w$, plus a constant $U$:

$$\sum_s \int_{(\mathbb R^3)^N} \Big(\frac12\sum_{i, a} |G(s, (i, a))(x)|^2 +
\Big(\sum_i w(x_i) + \sum_{i < j} |x_i - x_j|^{-1}\Big)|\Psi(s, x)|^2\Big)\,dx + U,$$

the quadratic form of $\sum_i (-\frac12\Delta_i + w(x_i)) + \sum_{i<j} |x_i - x_j|^{-1} + U$.

Source: M. Lewin, E. H. Lieb and R. Seiringer, *Universal Functionals in Density Functional
Theory*, in *Density Functional Theory*, Springer (2023), 115–182, §2.1, Eq. (2) and the
definition of the ground-state energy after it, with the pair potential $1/|r|$; numbers from
arXiv:1912.10424v4; https://doi.org/10.1007/978-3-031-22340-2_3. -/
def manyBodyEnergy {q N : ℕ} (w : PhysicalSpace → ℝ) (U : ℝ)
    (Ψ : (Fin N → Fin q) → (Fin N → PhysicalSpace) → ℂ)
    (G : (Fin N → Fin q) → (Fin N × Fin 3) → (Fin N → PhysicalSpace) → ℂ) : ℝ :=
  (∑ s, ∫ x, ((1 / 2) * ∑ p, ‖G s p x‖ ^ 2 + (∑ i, w (x i)) * ‖Ψ s x‖ ^ 2 +
    electronRepulsion x * ‖Ψ s x‖ ^ 2)) + U

/-- The ground-state energy of $N$ electrons with $q$ spin values in the one-body potential $w$,
plus the constant $U$: the infimum of the energy above over admissible states $(\Psi, G)$, and
$0$ when that set of energies is empty or not bounded below.

Source: M. Lewin, E. H. Lieb and R. Seiringer, *Universal Functionals in Density Functional
Theory*, in *Density Functional Theory*, Springer (2023), 115–182, §2.1, the definition of the
ground-state energy after Eq. (3); numbers from arXiv:1912.10424v4;
https://doi.org/10.1007/978-3-031-22340-2_3. -/
def manyBodyGroundStateEnergy (q N : ℕ) (w : PhysicalSpace → ℝ) (U : ℝ) : ℝ :=
  sInf {E : ℝ | ∃ Ψ G, IsAdmissibleState q N Ψ G ∧ E = manyBodyEnergy w U Ψ G}

/-- The clamped-nuclei ground-state energy $E^{\mathrm Q}_N(Z_k, R_k)$ of $N$ electrons with
$q$ spin values: the ground-state energy above in the potential $-V$ of the nuclei, plus their
repulsion $U$.

Source: J. P. Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of Mathematics
158 (2003), 509–576, §3, Eq. (25), one nucleus at the origin and two spin values;
https://doi.org/10.4007/annals.2003.158.509. Several nuclei: E. H. Lieb and B. Simon, *The
Thomas-Fermi theory of atoms, molecules and solids*, Advances in Mathematics 23 (1977), 22–116,
as cited in J. P. Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of
Mathematics 158 (2003), 509–576, §1, the sentence on Teller's no-binding theorem, reference [17]
(not read; unverified). -/
def clampedNucleiEnergy (q N : ℕ) {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace) : ℝ :=
  manyBodyGroundStateEnergy q N (fun x => -nuclearPotential Z R x) (nuclearRepulsion Z R)

end Domains.Chemistry.ElectronicStructure
