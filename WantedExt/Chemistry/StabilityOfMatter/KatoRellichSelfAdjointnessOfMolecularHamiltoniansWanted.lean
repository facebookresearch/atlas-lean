/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Domains.Chemistry.StabilityOfMatter.CoulombHamiltonian

/-! # Kato–Rellich self-adjointness of molecular Coulomb Hamiltonians -/

@[expose] public section

namespace WantedExt.Chemistry.StabilityOfMatter

open Domains.Chemistry.StabilityOfMatter

open MeasureTheory

/-- **Kato's theorem.** Hartree atomic units. Consider $n$ particles with masses $m_i > 0$ and
real charges $e_i$, each with $q \ge 1$ spin states, $K$ clamped real charges $Z_k$ at positions
$R_k$ (not necessarily distinct), a real constant $U$, and

$$H = \sum_{i=1}^{n} -\frac{1}{2 m_i} \Delta_i + W, \qquad
  W = \sum_{1 \le i < j \le n} \frac{e_i e_j}{|y_i - y_j|}
  + \sum_{i=1}^{n} \sum_{k=1}^{K} \frac{e_i Z_k}{|y_i - R_k|} + U,$$

on smooth compactly supported functions in $L^2((\mathbb{R}^3 \times \{1, \dots, q\})^n)$.
Then:

1. there is a self-adjoint operator $T$ whose graph is the closure of the graph of $H$ on smooth
compactly supported functions, and whose domain is the domain of the closure of the full
Laplacian $\sum_i \Delta_i$ on smooth compactly supported functions;
2. $H$ is bounded below: $\langle \psi, H\psi \rangle \ge c \|\psi\|^2$ for some real $c$ and
every smooth compactly supported $\psi$;
3. $W$ has relative bound $0$: for every $\varepsilon > 0$ there is $C_\varepsilon$ with
$\|W\psi\| \le \varepsilon \|\sum_i \Delta_i \psi\| + C_\varepsilon \|\psi\|$ for every smooth
compactly supported $\psi$;
4. every permutation of the particles that preserves the masses and the charges, acting jointly
on positions and spin labels, maps the graph of $T$ into itself.

Sources: T. Kato, Fundamental Properties of Hamiltonian Operators of Schrödinger Type, Trans.
Amer. Math. Soc. 70 (1951), 195–211 (not read; unverified), https://doi.org/10.2307/1990366;
G. Teschl, Mathematical Methods in Quantum Mechanics, Graduate Studies in Mathematics 99,
American Mathematical Society, 2009, §11.1, Theorem 11.1, p. 241, and §6.1, Theorem 6.4, p. 135,
read in the author's online edition, https://doi.org/10.1090/gsm/099, which give clauses 1 to 3
for equal masses without spin; T. Kato, Perturbation Theory for Linear Operators, Springer, 1995,
Chapter V (not read; unverified), https://doi.org/10.1007/978-3-642-66282-9. -/
public theorem_wanted katoRellich_selfAdjoint_molecularHamiltonian :
    ∀ (n q K : ℕ) (m e : Fin n → ℝ) (Z : Fin K → ℝ) (R : Fin K → Fin 3 → ℝ) (U : ℝ),
      1 ≤ q → (∀ i, 0 < m i) →
      (∃ T : WaveSpace n q →ₗ.[ℂ] WaveSpace n q, IsSelfAdjoint T ∧
        (∀ f g : WaveSpace n q, (∃ h : f ∈ T.domain, T ⟨f, h⟩ = g) ↔
          InClosureGraph IsSmoothCompactWave (coulombAction m e Z R U) f g) ∧
        (∀ f : WaveSpace n q, f ∈ T.domain ↔
          ∃ g, InClosureGraph IsSmoothCompactWave fullLaplacian f g)) ∧
      (∃ c : ℝ, ∀ φ : SpinWaveFn n q, IsSmoothCompactWave φ →
        c * waveNormSq φ ≤ energyExpectation (coulombAction m e Z R U) φ) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ φ : SpinWaveFn n q, IsSmoothCompactWave φ →
        eLpNorm (fun p => (coulombPotential e Z R U p.2 : ℂ) * onConfig φ p) 2
            (configMeasure n q) ≤
          ENNReal.ofReal ε * eLpNorm (onConfig (fullLaplacian φ)) 2 (configMeasure n q) +
            ENNReal.ofReal C * eLpNorm (onConfig φ) 2 (configMeasure n q)) ∧
      (∀ π : Equiv.Perm (Fin n), m ∘ ⇑π = m → e ∘ ⇑π = e →
        ∀ f g f' g' : WaveSpace n q,
          InClosureGraph IsSmoothCompactWave (coulombAction m e Z R U) f g →
          (⇑f' =ᵐ[configMeasure n q] fun p => f (p.1 ∘ ⇑π, p.2 ∘ ⇑π)) →
          (⇑g' =ᵐ[configMeasure n q] fun p => g (p.1 ∘ ⇑π, p.2 ∘ ⇑π)) →
          InClosureGraph IsSmoothCompactWave (coulombAction m e Z R U) f' g')

end WantedExt.Chemistry.StabilityOfMatter
