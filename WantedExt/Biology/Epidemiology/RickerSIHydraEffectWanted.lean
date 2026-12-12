/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Hydra effects in a discrete-time Ricker SI model

Hosts reproduce with Ricker growth `g x = r x e^{-b x}`, survive a generation with probability
`1 - d`, and a susceptible host escapes infection with probability `e^{-β I}` when `I` hosts are
infected. Infected hosts reproduce with relative fecundity `w ∈ [0, 1]`, so that the fecundity
reduction is `w̃ = 1 - w`, and die of the disease with probability `μ ∈ [0, 1]`. The disease-free
and the with-disease systems are `diseaseFreeStep` and `withDiseaseStep`.

A *classical* hydra effect at a fixed point, with respect to a parameter `α` that reduces
individual fitness, is an increase of the total population `T* = S* + I*` with `α`, along the
implicit functions `S*(α)`, `I*(α)` given by the fixed-point equations (`IsFixedPointBranch`,
`totalDeriv`). An *infection-induced* hydra effect is a fixed point of the with-disease system
whose total population exceeds the disease-free fixed point `diseaseFreeFixedPoint`.

## Main definitions

* `diseaseFreeStep`, `withDiseaseStep`: the two systems.
* `diseaseFreeFixedPoint`: the value `(1 / b) log (r / d)`, which the statement below says is a
  positive fixed point of the disease-free system when `0 < d < r`.
* `IsEndemicFixedPoint`: a fixed point of the with-disease system with a positive infected class.

## Main statement

* `endemic_fixedPoint_and_hydra_effects`: existence, uniqueness and the effective-density
  inequality of the endemic fixed point, the implication from a classical hydra effect in the
  disease-induced mortality to one in the fecundity reduction, and a sufficient condition for an
  infection-induced hydra effect.

## References

* L. F. Strube, S. Elgart and L. M. Childs, *Infection-induced increases to population size
  during cycles in a discrete-time epidemic model*, Journal of Mathematical Biology 88 (2024),
  60, <https://doi.org/10.1007/s00285-024-02074-z>: Eqs. (1)-(7), Theorem 1, Lemmas 2-4,
  Theorem 5 and Appendix B.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.RickerSIHydraEffectWanted

open Filter Topology

/-- **Disease-free Ricker population map.** A population `S` of susceptible hosts reproduces with
Ricker growth `r S e^{-b S}`, with maximal per-capita growth `r > 0` and density dependence
`b > 0`, and the hosts present survive the generation with probability `1 - d`, so the next
generation is `r S e^{-b S} + (1 - d) S`.

Source: L. F. Strube, S. Elgart and L. M. Childs, J. Math. Biol. 88 (2024) 60, Eq. (1). -/
noncomputable def diseaseFreeStep (r b d S : ℝ) : ℝ :=
  r * S * Real.exp (-(b * S)) + (1 - d) * S

/-- **With-disease Ricker SI map.** With `S` susceptible and `I` infected hosts, reproduction uses
the effective density `S + w I`, infected hosts having relative fecundity `w`; a susceptible host
that survives the generation, with probability `1 - d`, escapes infection with probability
`e^{-β I}`, and an infected host that survives it dies of the disease with probability `μ`. The
next generation is

`S' = r (S + w I) e^{-b (S + w I)} + (1 - d) S e^{-β I}`,
`I' = (1 - d) S (1 - e^{-β I}) + (1 - d) (1 - μ) I`.

Source: L. F. Strube, S. Elgart and L. M. Childs, J. Math. Biol. 88 (2024) 60, Eq. (2). -/
noncomputable def withDiseaseStep (r b d β w μ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (r * (p.1 + w * p.2) * Real.exp (-(b * (p.1 + w * p.2))) +
      (1 - d) * p.1 * Real.exp (-(β * p.2)),
    (1 - d) * p.1 * (1 - Real.exp (-(β * p.2))) + (1 - d) * (1 - μ) * p.2)

/-- **Disease-free fixed point.** The value `S̄* = (1 / b) log (r / d)`;
`endemic_fixedPoint_and_hydra_effects` states that it is a positive fixed point of
`diseaseFreeStep r b d` when `0 < d < r` and `b > 0`.

Source: L. F. Strube, S. Elgart and L. M. Childs, J. Math. Biol. 88 (2024) 60, the display after
Eq. (7). -/
noncomputable def diseaseFreeFixedPoint (r b d : ℝ) : ℝ :=
  Real.log (r / d) / b

/-- **Endemic fixed point of the with-disease system.** A fixed point `p = (S*, I*)` of
`withDiseaseStep r b d β w μ` whose infected class is positive, `I* > 0`.

Source: L. F. Strube, S. Elgart and L. M. Childs, J. Math. Biol. 88 (2024) 60, Lemma 4. -/
def IsEndemicFixedPoint (r b d β w μ : ℝ) (p : ℝ × ℝ) : Prop :=
  withDiseaseStep r b d β w μ p = p ∧ 0 < p.2

/- The constant `C = b (1 - ν) / (β (1 - d))` of the one-dimensional fixed-point equation of the
with-disease system, where `ν = (1 - d) (1 - μ)` is the probability that an infected host survives
a generation (Lemma 3 of the source). -/
noncomputable def oneDimConstant (b d β μ : ℝ) : ℝ :=
  b * (1 - (1 - d) * (1 - μ)) / (β * (1 - d))

/- A differentiable branch of fixed points of a family `sys` of systems through the parameter value
`α₀`: near `α₀`, `F α` is a fixed point of the system `sys α`, the branch is differentiable at `α₀`,
and it passes through `p` there. These are the implicit functions `S*(α)`, `I*(α)` of the source. -/
def IsFixedPointBranch (sys : ℝ → ℝ × ℝ → ℝ × ℝ) (F : ℝ → ℝ × ℝ) (α₀ : ℝ) (p : ℝ × ℝ) : Prop :=
  (∀ᶠ α in 𝓝 α₀, sys α (F α) = F α) ∧ DifferentiableAt ℝ F α₀ ∧ F α₀ = p

/- The derivative `∂T*/∂α` at `α₀` of the total population along a branch of fixed points. -/
noncomputable def totalDeriv (F : ℝ → ℝ × ℝ) (α₀ : ℝ) : ℝ :=
  deriv (fun α => (F α).1 + (F α).2) α₀

/-- **Endemic fixed point and hydra effects of the Ricker SI model.** Write `ν = (1 - d) (1 - μ)`
for the probability that an infected host survives a generation, `C = b (1 - ν) / (β (1 - d))`
(`oneDimConstant`) and `S̄* = (1 / b) log (r / d)` (`diseaseFreeFixedPoint`), and let `r`, `b` and
`β` be positive, `d ∈ (0, 1)`, `w ∈ [0, 1]` and `μ ∈ [0, 1]`. Then, for the system
`withDiseaseStep r b d β w μ`:

* **Disease-free fixed point.** If `d < r`, then `S̄*` is positive and is a fixed point of the
  disease-free system.
* **Endemic fixed point.** If `w = 1`, so that the infection does not reduce fecundity, or if
  `C ≥ 3`, the convexity condition the source's proof of Lemma 4 uses, then an endemic fixed point
  exists if and only if `d / r < e^{-C}`, and there is at most one.
* **Effective reproducing population.** Every endemic fixed point `(S*, I*)` satisfies
  `S* + w I* ≤ S̄*`: the density that drives reproduction never exceeds the disease-free level.
  The inequality is strict exactly when the infection costs an infected host some fitness,
  `d (1 - w) + μ (1 - d) > 0`.
* **Classical hydra effects.** Let `(S*, I*)` be an endemic fixed point at which `1` is not an
  eigenvalue of the derivative of the map, let `log (r / d) < w b d / (β (1 - d))`, and let the
  total population increase with the disease-induced mortality along a differentiable branch of
  fixed points through `(S*, I*)`, the fecundity `w` being held fixed. Then it also increases with
  the fecundity reduction `w̃ = 1 - w` along every differentiable branch of fixed points through
  `(S*, I*)` in which `w̃` varies and the disease-induced mortality is held fixed.
* **Infection-induced hydra effect.** If `w < 1 - β / b` and `d ≥ 1 / 2`, then every endemic fixed
  point has `S* + I* > S̄*`, whatever the disease-induced mortality `μ`: introducing the infection
  increases the total population.

Lemma 2 of the source prints `S* + w I* < S̄*` without an exception; at a fixed point that strict
inequality is equivalent to `d (1 - w) + μ (1 - d) > 0`, so an infection with no fitness cost
(`w = 1` and `μ = 0`) gives equality, and the statement above records the equality case. The
source defines the classical hydra effect in a parameter `α` as `∂S*/∂α + ∂I*/∂α > 0` for the
implicit functions given by the fixed-point equations, and computes it by a formula that divides
by the determinant of `J - I₂`, with `J` the derivative of the map at the fixed point; the
statement above therefore assumes that determinant nonzero, in the form that `1` is not an
eigenvalue of the derivative, which is also what makes the branch through a fixed point unique.
The source's hydra effects at a `k`-cycle and its numerical findings are not stated.

Source: L. F. Strube, S. Elgart and L. M. Childs, "Infection-induced increases to population size
during cycles in a discrete-time epidemic model", Journal of Mathematical Biology 88 (2024), 60,
Eqs. (1)-(7), Theorem 1, Lemmas 2-4, Theorem 5 and Appendix B,
https://doi.org/10.1007/s00285-024-02074-z. -/
theorem_wanted endemic_fixedPoint_and_hydra_effects
    (r b d β w μ : ℝ) (hr : 0 < r) (hb : 0 < b) (hβ : 0 < β)
    (hd : 0 < d) (hd1 : d < 1) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    (d < r → 0 < diseaseFreeFixedPoint r b d ∧
        diseaseFreeStep r b d (diseaseFreeFixedPoint r b d) = diseaseFreeFixedPoint r b d) ∧
      ((w = 1 ∨ 3 ≤ oneDimConstant b d β μ) →
        ((∃ p, IsEndemicFixedPoint r b d β w μ p) ↔
            d / r < Real.exp (-oneDimConstant b d β μ)) ∧
          ∀ p q, IsEndemicFixedPoint r b d β w μ p → IsEndemicFixedPoint r b d β w μ q →
            p = q) ∧
      (∀ p, IsEndemicFixedPoint r b d β w μ p →
          p.1 + w * p.2 ≤ diseaseFreeFixedPoint r b d ∧
            (p.1 + w * p.2 < diseaseFreeFixedPoint r b d ↔ 0 < d * (1 - w) + μ * (1 - d))) ∧
      (∀ p Fmort Ffec, IsEndemicFixedPoint r b d β w μ p →
          (∀ v : ℝ × ℝ, fderiv ℝ (withDiseaseStep r b d β w μ) p v = v → v = 0) →
          Real.log (r / d) < w * b * d / (β * (1 - d)) →
          IsFixedPointBranch (fun m => withDiseaseStep r b d β w m) Fmort μ p →
          IsFixedPointBranch (fun u => withDiseaseStep r b d β (1 - u) μ) Ffec (1 - w) p →
          0 < totalDeriv Fmort μ →
          0 < totalDeriv Ffec (1 - w)) ∧
      (∀ p, IsEndemicFixedPoint r b d β w μ p → w < 1 - β / b → 1 / 2 ≤ d →
          diseaseFreeFixedPoint r b d < p.1 + p.2)

end WantedExt.Biology.Epidemiology.RickerSIHydraEffectWanted
