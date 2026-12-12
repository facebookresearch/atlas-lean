/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

@[expose] public section

/-!
# Mite-free equilibria and colony collapse in the brood-adult bee-mite model

Messan, Rodriguez Messan, Chen and DeGrandi-Hoffman study a delay model of a
honeybee colony parasitized by *Varroa* mites, with brood `B`, adult bees `H`
and mites `M`, brood-to-adult development time `τ`, sigmoidal egg laying
`r H² / (K + H²)`, parasitism of brood and adults at rates `α_b B/(a+B) M` and
`α_h H/(a+H) M`, natural deaths `d_b, d_h, d_m`, and mites reproducing only on
brood at rate `c α_b B/(a+B)`. The maturation term carries the survival
probability `S t` of an egg laid at `t - τ`, and on the first phase
`0 < t ≤ τ` the source feeds the maturation term from the given brood history
instead of from the recruitment of `τ` earlier.

`BeeMiteParams` collects the parameters, `survival` is `S`, and
`IsSolution` is the two-phase system with the source's initial conditions (4).
Stability is stated directly over solutions: `LocallyAsymptoticallyStable`
asks that solutions whose history and initial values are close to the
equilibrium stay close and converge to it, `Unstable` is the failure of the
first half, and `GloballyAsymptoticallyStable` asks for convergence from every
admissible start.

The four statements are the source's Theorems 3.1, 3.2 and 3.3 as the page
carries them, including the page's correction to Theorem 3.1: the bound
`limsup (B + H + M) ≤ c r / min(d_b, d_h, d_m)` of the source holds as printed
only for `c ≥ 1`, so the statement below has `max(c, 1) r / min(d_b, d_h, d_m)`
beside the source's bound on `c (B + H) + M`.

Sources: Komi Messan, Marisabel Rodriguez Messan, Jun Chen and Gloria
DeGrandi-Hoffman, "Population dynamics of Varroa mite and honeybee: Effects of
parasitism with age structure and seasonality", Ecological Modelling 440
(2021), 109359, https://doi.org/10.1016/j.ecolmodel.2020.109359; read in
arXiv:2003.12089v2, whose numbering the page uses: Section 2 for the model and
Theorems 3.1, 3.2 and 3.3 of Section 3,
https://doi.org/10.48550/arXiv.2003.12089 (version 2).
-/

namespace WantedExt.Biology.PopulationDynamics.BeeMiteDelayWanted

open Filter Topology MeasureTheory

/-- The parameters of the brood-adult bee-mite delay model, all positive. -/
structure BeeMiteParams where
  /-- Maximal egg-laying rate. -/
  r : ℝ
  /-- Half-saturation constant of egg laying in the squared adult population. -/
  K : ℝ
  /-- Half-saturation constant of parasitism. -/
  a : ℝ
  /-- Parasitism rate on brood. -/
  αb : ℝ
  /-- Parasitism rate on adults. -/
  αh : ℝ
  /-- Mites produced per parasitized brood. -/
  c : ℝ
  /-- Natural death rate of brood. -/
  db : ℝ
  /-- Natural death rate of adults. -/
  dh : ℝ
  /-- Natural death rate of mites. -/
  dm : ℝ
  /-- Brood-to-adult development time. -/
  τ : ℝ
  r_pos : 0 < r
  K_pos : 0 < K
  a_pos : 0 < a
  αb_pos : 0 < αb
  αh_pos : 0 < αh
  c_pos : 0 < c
  db_pos : 0 < db
  dh_pos : 0 < dh
  dm_pos : 0 < dm
  τ_pos : 0 < τ

namespace BeeMiteParams

variable (p : BeeMiteParams)

/-- Egg laying, `r H² / (K + H²)`. -/
noncomputable def laying (H : ℝ) : ℝ := p.r * H ^ 2 / (p.K + H ^ 2)

/-- The probability `S t` that an egg laid at `t - τ` survives natural death
and parasitism of the brood to emerge as an adult at `t`. -/
noncomputable def survival (B M : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-∫ s in (t - p.τ)..t, (p.db + p.αb * M s / (p.a + B s)))

/-- The two-phase model of the source with its initial conditions (4): the
history on `[-τ, 0]`, the equations on `(0, τ]`, where the maturation term is
fed by the brood history, and the equations on `(τ, ∞)`. -/
structure IsSolution (B H M B₀ : ℝ → ℝ) : Prop where
  /-- The brood history is continuous and positive. -/
  history_continuous : ContinuousOn B₀ (Set.Icc (-p.τ) 0)
  history_pos : ∀ t ∈ Set.Icc (-p.τ) 0, 0 < B₀ t
  /-- The brood agrees with the history before time `0`. -/
  brood_history : ∀ t ∈ Set.Ico (-p.τ) 0, B t = B₀ t
  /-- The brood present at time `0` is the brood laid over the preceding
  development time, the source's item 7, `B 0 = ∫_{-τ}^0 B₀`. -/
  brood_initial : B 0 = ∫ s in (-p.τ)..0, B₀ s
  adult_history : ∀ t ∈ Set.Icc (-p.τ) 0, H t = H 0
  mite_history : ∀ t ∈ Set.Icc (-p.τ) 0, M t = M 0
  adult_initial_pos : 0 < H 0
  mite_initial_nonneg : 0 ≤ M 0
  /-- The trajectories are continuous from time `0` on, so that they are tied
  to the initial data. -/
  brood_continuous : ContinuousOn B (Set.Ici 0)
  adult_continuous : ContinuousOn H (Set.Ici 0)
  mite_continuous : ContinuousOn M (Set.Ici 0)
  /-- On the first phase the maturation term comes from the brood history;
  the equations hold as right derivatives. -/
  brood_first : ∀ t ∈ Set.Ico 0 p.τ,
    HasDerivWithinAt B (p.laying (H t) - p.αb * B t / (p.a + B t) * M t -
      p.db * B t - p.survival B M t * B₀ (t - p.τ)) (Set.Ici t) t
  adult_first : ∀ t ∈ Set.Ico 0 p.τ,
    HasDerivWithinAt H (p.survival B M t * B₀ (t - p.τ) -
      p.αh * H t / (p.a + H t) * M t - p.dh * H t) (Set.Ici t) t
  /-- After the first phase the maturation term comes from the recruitment of
  `τ` earlier. -/
  brood_later : ∀ t ≥ p.τ,
    HasDerivWithinAt B (p.laying (H t) - p.αb * B t / (p.a + B t) * M t -
      p.db * B t - p.survival B M t * p.laying (H (t - p.τ))) (Set.Ici t) t
  adult_later : ∀ t ≥ p.τ,
    HasDerivWithinAt H (p.survival B M t * p.laying (H (t - p.τ)) -
      p.αh * H t / (p.a + H t) * M t - p.dh * H t) (Set.Ici t) t
  /-- Mites reproduce on brood and die at a constant rate, throughout. -/
  mite : ∀ t ≥ (0 : ℝ),
    HasDerivWithinAt M (p.c * p.αb * B t / (p.a + B t) * M t - p.dm * M t)
      (Set.Ici t) t

/-- A solution starts within `δ` of the state `E`: its brood history, its
initial adult population and its initial mite population do. -/
def StartsNear (B H M : ℝ → ℝ) (δ : ℝ) (E : ℝ × ℝ × ℝ) : Prop :=
  (∀ t ∈ Set.Icc (-p.τ) 0, |B t - E.1| < δ) ∧ |H 0 - E.2.1| < δ ∧
    |M 0 - E.2.2| < δ

/-- The equilibrium `E` is locally asymptotically stable: solutions that start
close to it stay close, and those starting close enough converge to it. -/
def LocallyAsymptoticallyStable (E : ℝ × ℝ × ℝ) : Prop :=
  (∀ ε > 0, ∃ δ > 0, ∀ B H M B₀, p.IsSolution B H M B₀ →
      p.StartsNear B H M δ E →
      ∀ t ≥ (0 : ℝ), |B t - E.1| < ε ∧ |H t - E.2.1| < ε ∧ |M t - E.2.2| < ε) ∧
    ∃ δ > 0, ∀ B H M B₀, p.IsSolution B H M B₀ → p.StartsNear B H M δ E →
      Tendsto B atTop (𝓝 E.1) ∧ Tendsto H atTop (𝓝 E.2.1) ∧
        Tendsto M atTop (𝓝 E.2.2)

/-- The equilibrium `E` is unstable: some neighbourhood is left by solutions
starting arbitrarily close to it. -/
def Unstable (E : ℝ × ℝ × ℝ) : Prop :=
  ∃ ε > 0, ∀ δ > 0, ∃ B H M B₀, p.IsSolution B H M B₀ ∧
    p.StartsNear B H M δ E ∧ ∃ t ≥ (0 : ℝ),
      ε ≤ |B t - E.1| ∨ ε ≤ |H t - E.2.1| ∨ ε ≤ |M t - E.2.2|

/-- The equilibrium `E` is globally asymptotically stable: it is locally
asymptotically stable and every solution converges to it. -/
def GloballyAsymptoticallyStable (E : ℝ × ℝ × ℝ) : Prop :=
  p.LocallyAsymptoticallyStable E ∧
    ∀ B H M B₀, p.IsSolution B H M B₀ →
      Tendsto B atTop (𝓝 E.1) ∧ Tendsto H atTop (𝓝 E.2.1) ∧
        Tendsto M atTop (𝓝 E.2.2)

/-- The mite-free adult populations `H₁*` (`i = 0`) and `H₂*` (`i = 1`) of the
page. -/
noncomputable def adultEquilibrium (i : Fin 2) : ℝ :=
  p.r * Real.exp (-p.db * p.τ) / (2 * p.dh) *
    (1 + (if i = 0 then -1 else 1) *
      Real.sqrt (1 - (2 * p.dh * Real.exp (p.db * p.τ) / p.r) ^ 2 * p.K))

/-- The mite-free brood population belonging to `adultEquilibrium i`. -/
noncomputable def broodEquilibrium (i : Fin 2) : ℝ :=
  (1 - Real.exp (-p.db * p.τ)) / p.db * p.laying (p.adultEquilibrium i)

end BeeMiteParams

/-- **Positivity and boundedness** (Messan, Rodriguez Messan, Chen and
DeGrandi-Hoffman, Theorem 3.1). Brood and adults stay positive, mites stay
positive when they start positive and stay absent when they start absent, and
the populations are ultimately bounded. The source's bound on
`c (B + H) + M` is stated as printed; the bound on `B + H + M` carries the
page's correction, since the source's `c r / min(d_b, d_h, d_m)` holds only
for `c ≥ 1`.

Source: K. Messan, M. Rodriguez Messan, J. Chen and G. DeGrandi-Hoffman,
"Population dynamics of Varroa mite and honeybee", Ecol. Model. 440 (2021),
109359, Theorem 3.1 (Section 3 of arXiv:2003.12089v2). -/
theorem_wanted positivity_and_bounds (p : BeeMiteParams) (B H M B₀ : ℝ → ℝ)
    (hs : p.IsSolution B H M B₀) :
    (∀ t > (0 : ℝ), 0 < B t ∧ 0 < H t) ∧
      (0 < M 0 → ∀ t > (0 : ℝ), 0 < M t) ∧
      (M 0 = 0 → ∀ t ≥ (0 : ℝ), M t = 0) ∧
      (∀ ε > 0, ∀ᶠ t in atTop,
          p.c * (B t + H t) + M t ≤ p.c * p.r / min p.db (min p.dh p.dm) + ε) ∧
      ∀ ε > 0, ∀ᶠ t in atTop,
        B t + H t + M t ≤ max p.c 1 * p.r / min p.db (min p.dh p.dm) + ε

/-- **Solutions exist and are unique** . For every admissible brood history
and every admissible initial adult and mite population there is exactly one
solution of the two-phase model.

Source: K. Messan, M. Rodriguez Messan, J. Chen and G. DeGrandi-Hoffman,
"Population dynamics of Varroa mite and honeybee", Ecol. Model. 440 (2021),
109359, Section 2 and the standing assumptions of Section 3 (Section 2 of
arXiv:2003.12089v2). -/
theorem_wanted exists_unique_solution (p : BeeMiteParams) (B₀ : ℝ → ℝ)
    (h₀ : ContinuousOn B₀ (Set.Icc (-p.τ) 0))
    (hpos : ∀ t ∈ Set.Icc (-p.τ) 0, 0 < B₀ t) (h₁ m₁ : ℝ) (hh : 0 < h₁)
    (hm : 0 ≤ m₁) :
    ∃! BHM : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ),
      p.IsSolution BHM.1 BHM.2.1 BHM.2.2 B₀ ∧ BHM.2.1 0 = h₁ ∧ BHM.2.2 0 = m₁

/-- **The extinction equilibrium is stable** (Messan, Rodriguez Messan, Chen
and DeGrandi-Hoffman, Theorem 3.2). The colony-extinction state `(0, 0, 0)` is
always locally asymptotically stable, whatever the parameters.

Source: K. Messan, M. Rodriguez Messan, J. Chen and G. DeGrandi-Hoffman,
"Population dynamics of Varroa mite and honeybee", Ecol. Model. 440 (2021),
109359, Theorem 3.2 (Section 3 of arXiv:2003.12089v2). -/
theorem_wanted extinction_locallyAsymptoticallyStable (p : BeeMiteParams) :
    p.LocallyAsymptoticallyStable (0, 0, 0)

/-- **The mite-free equilibria** (Messan, Rodriguez Messan, Chen and
DeGrandi-Hoffman, Theorem 3.2). If `d_h < r e^(-d_b τ) / (2 √K)` there are two
mite-free equilibria, given by the page's formulas; the smaller colony is
always unstable, and the larger one is locally asymptotically stable exactly
when the mites' birth rate on its brood falls below their death rate.

Source: K. Messan, M. Rodriguez Messan, J. Chen and G. DeGrandi-Hoffman,
"Population dynamics of Varroa mite and honeybee", Ecol. Model. 440 (2021),
109359, Theorem 3.2 (Section 3 of arXiv:2003.12089v2). -/
theorem_wanted miteFree_equilibria (p : BeeMiteParams)
    (hp : p.dh < p.r * Real.exp (-p.db * p.τ) / (2 * Real.sqrt p.K)) :
    p.Unstable (p.broodEquilibrium 0, p.adultEquilibrium 0, 0) ∧
      (p.dm > p.c * p.αb * p.broodEquilibrium 1 /
          (p.a + p.broodEquilibrium 1) →
        p.LocallyAsymptoticallyStable
          (p.broodEquilibrium 1, p.adultEquilibrium 1, 0)) ∧
      (p.dm < p.c * p.αb * p.broodEquilibrium 1 /
          (p.a + p.broodEquilibrium 1) →
        p.Unstable (p.broodEquilibrium 1, p.adultEquilibrium 1, 0))

/-- **Colony collapse** (Messan, Rodriguez Messan, Chen and DeGrandi-Hoffman,
Theorem 3.3). If the adult death rate is too large for a mite-free
equilibrium to exist and the mites die faster than they can reproduce on
brood, the colony collapses from every admissible start.

Source: K. Messan, M. Rodriguez Messan, J. Chen and G. DeGrandi-Hoffman,
"Population dynamics of Varroa mite and honeybee", Ecol. Model. 440 (2021),
109359, Theorem 3.3 (Section 3 of arXiv:2003.12089v2). -/
theorem_wanted extinction_globallyAsymptoticallyStable (p : BeeMiteParams)
    (hp : p.dh > p.r * Real.exp (-p.db * p.τ) / (2 * Real.sqrt p.K))
    (hm : p.dm > p.c * p.αb) :
    p.GloballyAsymptoticallyStable (0, 0, 0)

end WantedExt.Biology.PopulationDynamics.BeeMiteDelayWanted
