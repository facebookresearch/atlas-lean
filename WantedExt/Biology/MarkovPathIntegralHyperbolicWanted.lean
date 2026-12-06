/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Closure
public import Mathlib.Topology.NhdsWithin
public import Mathlib.Algebra.Notation.Indicator

@[expose] public section

namespace WantedExt.Biology.MarkovPathIntegralHyperbolicWanted

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal NNReal Topology

/-- Path integral of `v` along `X`: for `t : ℝ`, `ω : Ω` and `j : Fin d`,
`(pathIntegral v X t ω) j = ∫ s in 0..t, v (X s ω) j`.
The integral is totalized; on finite intervals with piecewise-constant paths it is the
ordinary integral. -/
noncomputable def pathIntegral {n d : ℕ} {Ω : Type*}
    (v : Fin n → (Fin d → ℝ)) (X : ℝ → Ω → Fin n) (t : ℝ) (ω : Ω) :
    (Fin d → ℝ) :=
  fun j => ∫ s in (0 : ℝ)..t, v (X s ω) j

/-- Distribution vector: `distribVector v X P t x k` is
`P {ω | X t ω = k ∧ L(t, ω) ≤ x}` as a real number, with componentwise `≤`
on `Fin d → ℝ`. Here `L = pathIntegral v X t ω`. -/
noncomputable def distribVector {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (v : Fin n → (Fin d → ℝ)) (X : ℝ → Ω → Fin n) (P : Measure Ω)
    (t : ℝ) (x : Fin d → ℝ) : (Fin n → ℝ) :=
  fun k => (P {ω | X t ω = k ∧ ∀ j, pathIntegral v X t ω j ≤ x j}).toReal

/-- Velocity matrix `V j = diag (v · j)`: diagonal with `v i j` on the diagonal. -/
def velMatrix {n d : ℕ} (v : Fin n → (Fin d → ℝ)) (j : Fin d) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => v i j)

/-- `X` is a regular right-continuous jump Markov process with time-dependent
generator `Q`, in the sense of the source Definitions A.1–A.3: jointly measurable,
right-continuous almost surely, piecewise constant with finitely many jumps on each
finite interval almost surely (regular jump paths), and Markov with transition
matrices `trans s t` solving the forward integral equation for `Q` and giving the
finite-dimensional laws by the Markov factorization. -/
def IsRegularJumpMarkov {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ → Ω → Fin n) (Q : ℝ → Matrix (Fin n) (Fin n) ℝ) (P : Measure Ω) :
    Prop :=
  Measurable (Function.uncurry X) ∧
  (∀ t, Measurable (X t)) ∧
  (∀ᵐ ω ∂P, ∀ t ∈ Set.Ici (0 : ℝ), ContinuousWithinAt (fun s => X s ω)
    (Set.Ici t) t) ∧
  (∀ᵐ ω ∂P, ∀ T : ℝ, 0 ≤ T →
    ∃ N : ℕ, ∃ τ : Fin (N + 1) → ℝ, τ 0 = 0 ∧ τ (Fin.last N) = T ∧
      (∀ i j, i < j → τ i < τ j) ∧
      ∀ k : Fin N, ∀ s ∈ Set.Ico (τ k.castSucc) (τ k.succ),
        X s ω = X (τ k.castSucc) ω) ∧
  ∃ trans : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ,
    (∀ s t, 0 ≤ s → s ≤ t →
      (∀ i, (∑ j, trans s t i j) = 1) ∧ ∀ i j, 0 ≤ trans s t i j) ∧
    (∀ s t, 0 ≤ s → s ≤ t → ∀ i j,
      trans s t i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j +
        ∫ r in s..t, (∑ k, trans s r i k * Q r k j)) ∧
    ∀ m : ℕ, ∀ t : Fin (m + 1) → ℝ,
      (∀ i j, i ≤ j → t i ≤ t j) → 0 ≤ t 0 →
        ∀ k : Fin (m + 1) → Fin n,
          (P {ω | ∀ i, X (t i) ω = k i}).toReal =
            (P {ω | X (t 0) ω = k 0}).toReal *
              ∏ i : Fin m, trans (t i.castSucc) (t i.succ)
                (k i.castSucc) (k i.succ)

/-- **Hyperbolic system for path integrals of a Markov chain.**
Let `X` be a regular right-continuous jump Markov process on `Fin n` with
time-dependent conservative generator `Q`, continuous and bounded on `ℝ₊`, with
`qᵢ = -qᵢᵢ` either identically zero or everywhere positive with infinite integral
(so the chain does not get stuck in a transient rate-zero regime). For
`v : Fin n → (Fin d → ℝ)` let `L(t) = ∫₀ᵗ v (X s) ds` (`pathIntegral`) and
`Fₖ(t, x) = P {X t = k, L t ≤ x}` (`distribVector`), with `F = (F₁, …, Fₙ)` as a
row vector and `Vⱼ = diag (vⱼ)` (`velMatrix`). Then, if `F` is Lipschitz on an
open `U ⊆ ℝ₊ × ℝᵈ` (hence `t > 0` on `U`), `∂ₜF + ∑ⱼ ∂_{xⱼ}F Vⱼ = F Q(t)` almost
everywhere in `U`, and `Fₖ(t, x) → 𝟙_{ℝ₊ᵈ}(x) P {X 0 = k}` as `t → 0⁺` for
`x` outside the boundary of the nonnegative orthant. Finiteness of the state
space, its nonemptiness (`NeZero n`), joint measurability of `X` and
measurability of the distribution events (`hFmeas`) are the source's standard
conditions, supplied here since the page is terse.

Sources: Alexey Miroshnikov and Matthias Steinrücken, *Computing the joint
distribution of the total tree length across loci in populations with variable
size*, Theor. Popul. Biol. 118 (2017), 1–19,
https://doi.org/10.1016/j.tpb.2017.09.002 ; preprint arXiv:1609.08880,
Appendix A, Definitions A.1–A.3 and Propositions A.5, A.8, A.14,
https://doi.org/10.48550/arXiv.1609.08880. -/
public theorem_wanted markovPathIntegral_hyperbolicSystem
    {n d : ℕ} [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ → Ω → Fin n)
    (Q : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → (Fin d → ℝ))
    (hX : IsRegularJumpMarkov X Q P)
    (hQcont : ContinuousOn Q (Set.Ici (0 : ℝ)))
    (hQbdd : ∀ i j, MemLp (fun t => Q t i j) ∞
      (volume.restrict (Set.Ici (0 : ℝ))))
    (hQcons : ∀ t ∈ Set.Ici (0 : ℝ),
      (∀ i, (∑ j, Q t i j) = 0) ∧ ∀ i j, i ≠ j → 0 ≤ Q t i j)
    (hq : ∀ i, (∀ t ∈ Set.Ici (0 : ℝ), Q t i i = 0) ∨
      ((∀ t ∈ Set.Ici (0 : ℝ), 0 < -(Q t i i)) ∧
        ∫⁻ s in Set.Ici (0 : ℝ), ENNReal.ofReal (-(Q s i i)) ∂volume = ⊤))
    (hFmeas : ∀ t ∈ Set.Ici (0 : ℝ), ∀ x : Fin d → ℝ, ∀ k : Fin n,
      MeasurableSet {ω | X t ω = k ∧ ∀ j, pathIntegral v X t ω j ≤ x j}) :
    (∀ U : Set (ℝ × (Fin d → ℝ)), IsOpen U → U ⊆ {p | 0 ≤ p.1} →
      (∀ k, ∃ K : ℝ≥0, LipschitzOnWith K
        (fun p : ℝ × (Fin d → ℝ) => distribVector v X P p.1 p.2 k) U) →
      ∀ᵐ p ∂(volume.restrict U),
        (fun k => deriv (fun s => distribVector v X P s p.2 k) p.1) +
          ∑ j, Matrix.vecMul
            (fun k => deriv (fun y => distribVector v X P p.1
              (Function.update p.2 j y) k) (p.2 j)) (velMatrix v j) =
          Matrix.vecMul (distribVector v X P p.1 p.2) (Q p.1)) ∧
    ∀ k : Fin n, ∀ x : Fin d → ℝ,
      x ∉ frontier {y | ∀ j, 0 ≤ y j} →
        Filter.Tendsto (fun t => distribVector v X P t x k) (𝓝[>] (0 : ℝ))
          (𝓝 (Set.indicator {y | ∀ j, 0 ≤ y j} 1 x *
            (P {ω | X 0 ω = k}).toReal))

end WantedExt.Biology.MarkovPathIntegralHyperbolicWanted
