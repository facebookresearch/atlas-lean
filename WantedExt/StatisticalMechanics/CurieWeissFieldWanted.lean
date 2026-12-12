/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Chemistry.FiniteEnsembles
public import PhyslibExt.CondensedMatter.IsingModel.Gibbs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The Curie–Weiss mean-field magnet in a field

In the Curie–Weiss model on `N` spins every spin couples to every other with strength `J / N`,
and an external field `h` acts on each spin. The wanted statement gives the limit of the free
energy per spin as the minimum of a one-variable function `φ_{β,h}`, the mean-field equation
`m = tanh (β (J m + h))` for its minimizers, the pitchfork at `β J = 1` in zero field, and the
spontaneous magnetization with its critical behaviour.

Source: S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems: A Concrete
Mathematical Introduction*, Cambridge University Press, 2017, Chapter 2, "The Curie–Weiss model"
(authors' online version, https://www.unige.ch/~velenik/smbook/Curie-Weiss_Model.pdf).
-/

@[expose] public section

open Filter Topology Set

namespace WantedExt.StatisticalMechanics.CurieWeissField

/-- The total spin `∑_i σ_i` of a configuration of `N` spins `σ_i ∈ {-1, 1}`. -/
noncomputable def totalSpin {N : ℕ} (σ : StatMech.ConfigSpace (Fin N)) : ℝ :=
  ∑ i, StatMech.Ising.spin σ i

/-- The **Curie–Weiss Hamiltonian** with coupling `J` and field `h` on `N` spins:
`H_N(σ) = -(J / (2N)) (∑_i σ_i)² - h ∑_i σ_i`. -/
noncomputable def hamiltonian (J h : ℝ) (N : ℕ) (σ : StatMech.ConfigSpace (Fin N)) : ℝ :=
  -(J / (2 * N)) * totalSpin σ ^ 2 - h * totalSpin σ

/-- The **free energy per spin** `f_N = -(1 / (β N)) ln Z_N`, where
`Z_N = ∑_σ exp (-β H_N(σ))` is the partition function of the Hamiltonian. -/
noncomputable def freeEnergy (J h β : ℝ) (N : ℕ) : ℝ :=
  -(1 / (β * N)) * Real.log (Chemistry.FiniteEnsembles.partitionFunction (hamiltonian J h N) β)

/-- The function `I(m) = ((1 + m) / 2) ln ((1 + m) / 2) + ((1 - m) / 2) ln ((1 - m) / 2)`,
read on `[-1, 1]`; at `m = ±1` the vanishing term is `0 ln 0 = 0`. -/
noncomputable def rate (m : ℝ) : ℝ :=
  (1 + m) / 2 * Real.log ((1 + m) / 2) + (1 - m) / 2 * Real.log ((1 - m) / 2)

/-- The **mean-field free energy** `φ_{β,h}(m) = -(J / 2) m² - h m + (1 / β) I(m)`. -/
noncomputable def meanFieldFreeEnergy (J h β : ℝ) (m : ℝ) : ℝ :=
  -(J / 2) * m ^ 2 - h * m + 1 / β * rate m

/-- **The Curie–Weiss mean-field magnet.** Let `J > 0`. For `β > 0` and real `h`:

1. the free energy per spin `f_N` converges, as `N → ∞`, to the minimum of `φ_{β,h}` over
   `[-1, 1]` (which is attained);
2. every minimizer of `φ_{β,h}` on `[-1, 1]` lies in `(-1, 1)` and solves the mean-field equation
   `m = tanh (β (J m + h))`; for `h ≠ 0` the minimizer is unique and has the sign of `h`
   (`0 < m h`);
3. for `h = 0`: if `β J ≤ 1`, then `0` is the only solution of `m = tanh (β J m)` and the only
   minimizer; if `β J > 1`, there is `m* ∈ (0, 1)` such that the solutions are exactly `0` and
   `±m*`, and the minimizers are exactly `±m*`;
4. for any choice `m(β, h)` of minimizer of `φ_{β,h}` for `h > 0`, `m(β, h)` tends, as `h ↓ 0`,
   to `0` if `β J ≤ 1` and to the solution `m*(β) ∈ (0, 1)` of `m = tanh (β J m)` if `β J > 1`;
   and for any choice of such solutions `m*(β)` for `β J > 1`,
   `m*(β)² / (3 (β J - 1)) → 1` as `β J ↓ 1`.

With `β = 1 / (k_B T)`, the condition `β J > 1` reads `T < T_c = J / k_B`.

Source: Friedli and Velenik (2017), Chapter 2: Definition 2.1, Eq. (2.2); Definition 2.4,
Eq. (2.5); Proposition 2.5, Eq. (2.6); Theorem 2.2 and Eq. (2.12); Theorem 2.8, Eqs.
(2.14)–(2.17); Theorem 2.9, Eq. (2.24). Their Hamiltonian includes the inverse temperature: it is
this statement's `β H_N` with their `2 d β` equal to `β J` here and their field equal to `β h`
here, and their limits are stated for the pressure `lim N⁻¹ ln Z_N = -β lim f_N`. -/
public theorem_wanted curieWeiss_meanField (J : ℝ) (hJ : 0 < J) :
    (∀ β h : ℝ, 0 < β → ∃ m₀ ∈ Icc (-1 : ℝ) 1,
      IsMinOn (meanFieldFreeEnergy J h β) (Icc (-1) 1) m₀ ∧
      Tendsto (fun N : ℕ ↦ freeEnergy J h β N) atTop (𝓝 (meanFieldFreeEnergy J h β m₀))) ∧
    (∀ β h : ℝ, 0 < β →
      (∀ m ∈ Icc (-1 : ℝ) 1, IsMinOn (meanFieldFreeEnergy J h β) (Icc (-1) 1) m →
        m ∈ Ioo (-1) 1 ∧ m = Real.tanh (β * (J * m + h))) ∧
      (h ≠ 0 → (∃! m, m ∈ Icc (-1 : ℝ) 1 ∧
          IsMinOn (meanFieldFreeEnergy J h β) (Icc (-1) 1) m) ∧
        ∀ m ∈ Icc (-1 : ℝ) 1, IsMinOn (meanFieldFreeEnergy J h β) (Icc (-1) 1) m →
          0 < m * h)) ∧
    (∀ β : ℝ, 0 < β →
      (β * J ≤ 1 → (∀ m : ℝ, m = Real.tanh (β * J * m) ↔ m = 0) ∧
        ∀ m ∈ Icc (-1 : ℝ) 1, IsMinOn (meanFieldFreeEnergy J 0 β) (Icc (-1) 1) m ↔ m = 0) ∧
      (1 < β * J → ∃ mstar ∈ Ioo (0 : ℝ) 1,
        (∀ m : ℝ, m = Real.tanh (β * J * m) ↔ m = 0 ∨ m = mstar ∨ m = -mstar) ∧
        ∀ m ∈ Icc (-1 : ℝ) 1,
          IsMinOn (meanFieldFreeEnergy J 0 β) (Icc (-1) 1) m ↔ m = mstar ∨ m = -mstar)) ∧
    (∀ β : ℝ, 0 < β → ∀ mf : ℝ → ℝ,
      (∀ h > 0, mf h ∈ Icc (-1 : ℝ) 1 ∧
        IsMinOn (meanFieldFreeEnergy J h β) (Icc (-1) 1) (mf h)) →
      (β * J ≤ 1 → Tendsto mf (𝓝[>] 0) (𝓝 0)) ∧
      ∀ mstar ∈ Ioo (0 : ℝ) 1, 1 < β * J → mstar = Real.tanh (β * J * mstar) →
        Tendsto mf (𝓝[>] 0) (𝓝 mstar)) ∧
    ∀ mstar : ℝ → ℝ,
      (∀ β : ℝ, 1 < β * J → mstar β ∈ Ioo (0 : ℝ) 1 ∧ mstar β = Real.tanh (β * J * mstar β)) →
      Tendsto (fun β ↦ mstar β ^ 2 / (3 * (β * J - 1))) (𝓝[>] (1 / J)) (𝓝 1)

end WantedExt.StatisticalMechanics.CurieWeissField
