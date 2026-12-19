/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas

@[expose] public section

namespace WantedExt.Biology.SEIAQRUniformPersistenceWanted

noncomputable section

structure Parameters where
  Λ : ℝ
  β : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  p : ℝ
  q₁ : ℝ
  q₂ : ℝ
  r₁ : ℝ
  r₂ : ℝ
  r₃ : ℝ

def Parameters.Positive (P : Parameters) : Prop :=
  0 < P.Λ ∧ 0 < P.β ∧ 0 < P.a ∧ 0 < P.b ∧ 0 < P.c ∧ 0 < P.d ∧
    0 < P.p ∧ P.p < 1 ∧ 0 < P.q₁ ∧ 0 < P.q₂ ∧
    0 < P.r₁ ∧ 0 < P.r₂ ∧ 0 < P.r₃

def B₁ (P : Parameters) : ℝ := P.q₁ + P.r₁ + P.d

def B₂ (P : Parameters) : ℝ := P.q₂ + P.r₂ + P.d

def Rc (P : Parameters) : ℝ :=
  P.a * P.β / (P.c + P.d) +
    P.p * P.c * P.β / ((P.c + P.d) * B₁ P) +
    P.b * P.c * P.β * (1 - P.p) / ((P.c + P.d) * B₂ P)

def S₀ (P : Parameters) : ℝ := P.Λ / P.d

def EStar (P : Parameters) : ℝ :=
  P.Λ * (Rc P - 1) / ((P.c + P.d) * Rc P)

def IStar (P : Parameters) : ℝ :=
  P.p * P.c * P.Λ * (Rc P - 1) / (B₁ P * (P.c + P.d) * Rc P)

def AStar (P : Parameters) : ℝ :=
  (1 - P.p) * P.c * P.Λ * (Rc P - 1) / (B₂ P * (P.c + P.d) * Rc P)

def m (P : Parameters) : ℝ := max (max P.a P.b) 1

def B (P : Parameters) : ℝ := min (B₁ P) (B₂ P)

def T₁ (P : Parameters) (θ η : ℝ) : ℝ :=
  max (-(1 / B₁ P) * Real.log ((η - θ) * IStar P / (S₀ P - θ * IStar P)))
    (-(1 / B₂ P) * Real.log ((η - θ) * AStar P / (S₀ P - θ * AStar P)))

def T₂ (P : Parameters) (η : ℝ) : ℝ :=
  -(1 / (P.d * (η * (Rc P - 1) + 1))) *
    Real.log (((1 - η) * (1 - 1 / Rc P)) /
      (1 - P.d * (η * (Rc P - 1) + 1) / (P.β * m P)))

def α (P : Parameters) (η : ℝ) : ℝ :=
  -(1 / B P) * Real.log ((1 - η) * (1 - 1 / Rc P))

def T (P : Parameters) (θ η : ℝ) : ℝ := max (T₁ P θ η + T₂ P η) (α P η)

def ν (P : Parameters) (θ η : ℝ) : ℝ :=
  θ * EStar P * Real.exp ((P.a * P.d / m P - P.c - P.d) * T P θ η)

def v₁ (P : Parameters) (θ η : ℝ) : ℝ := P.p * P.c * ν P θ η / B₁ P

def v₂ (P : Parameters) (θ η : ℝ) : ℝ := (1 - P.p) * P.c * ν P θ η / B₂ P

def vQ (P : Parameters) (θ η : ℝ) : ℝ :=
  (P.q₁ * v₁ P θ η + P.q₂ * v₂ P θ η) / (P.r₃ + P.d)

def vR (P : Parameters) (θ η : ℝ) : ℝ :=
  (P.r₁ * v₁ P θ η + P.r₂ * v₂ P θ η + P.r₃ * vQ P θ η) / P.d

def N (S E I A Q R : ℝ → ℝ) (t : ℝ) : ℝ :=
  S t + E t + I t + A t + Q t + R t

structure IsSolution (P : Parameters) (S E I A Q R : ℝ → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ t →
    0 ≤ S t ∧ 0 ≤ E t ∧ 0 ≤ I t ∧ 0 ≤ A t ∧ 0 ≤ Q t ∧ 0 ≤ R t
  susceptible : ∀ t, 0 ≤ t → HasDerivWithinAt S
    (P.Λ - P.β * (S t / N S E I A Q R t) *
      (P.a * E t + I t + P.b * A t) - P.d * S t) (Set.Ici 0) t
  exposed : ∀ t, 0 ≤ t → HasDerivWithinAt E
    (P.β * (S t / N S E I A Q R t) *
      (P.a * E t + I t + P.b * A t) - (P.c + P.d) * E t) (Set.Ici 0) t
  symptomatic : ∀ t, 0 ≤ t → HasDerivWithinAt I
    (P.p * P.c * E t - B₁ P * I t) (Set.Ici 0) t
  asymptomatic : ∀ t, 0 ≤ t → HasDerivWithinAt A
    ((1 - P.p) * P.c * E t - B₂ P * A t) (Set.Ici 0) t
  quarantined : ∀ t, 0 ≤ t → HasDerivWithinAt Q
    (P.q₁ * I t + P.q₂ * A t - (P.r₃ + P.d) * Q t) (Set.Ici 0) t
  recovered : ∀ t, 0 ≤ t → HasDerivWithinAt R
    (P.r₁ * I t + P.r₂ * A t + P.r₃ * Q t - P.d * R t) (Set.Ici 0) t

def PositiveInitialData (S E I A Q R : ℝ → ℝ) : Prop :=
  0 < S 0 ∧ 0 < E 0 ∧ 0 < I 0 ∧ 0 < A 0 ∧ 0 < Q 0 ∧ 0 < R 0

def lowerLimit (f : ℝ → ℝ) : EReal :=
  Filter.liminf (fun t : ℝ => (f t : EReal)) Filter.atTop

def PersistsAbove (S E I A Q R : ℝ → ℝ) (ε : ℝ) : Prop :=
  (ε : EReal) ≤ lowerLimit S ∧ (ε : EReal) ≤ lowerLimit E ∧
    (ε : EReal) ≤ lowerLimit I ∧ (ε : EReal) ≤ lowerLimit A ∧
    (ε : EReal) ≤ lowerLimit Q ∧ (ε : EReal) ≤ lowerLimit R

def UniformlyPersistent (P : Parameters) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ S E I A Q R : ℝ → ℝ,
    IsSolution P S E I A Q R → PositiveInitialData S E I A Q R →
      PersistsAbove S E I A Q R ε

/-- Uniform persistence of the SEIAQR quarantine model with explicit lower bounds.
For positive parameters, `0 < p < 1`, and `Rc > 1`, every nonnegative global
forward-time solution with all six initial populations strictly positive satisfies
the displayed bounds for any `0 < θ < η < 1`. Derivatives are taken within
`[0, ∞)`, including the right derivative at zero. All lower limits are extended-real
`liminf` along real time tending to `+∞`, and finite bounds are coerced to `EReal`.
The page's analogous recovered-class bound is made explicit as
`(r₁ v₁ + r₂ v₂ + r₃ vQ) / d`, where `vQ = (q₁ v₁ + q₂ v₂) / (r₃ + d)`.
Uniform persistence means that one strictly positive lower bound, depending only
on the parameters, applies to all six lower limits for every such solution.

Source: Song-bai Guo, Yu-ling Xue, Xi-liang Li and Zuo-huan Zheng,
"A Novel Analysis Approach of Uniform Persistence for an Epidemic Model with
Quarantine and Standard Incidence Rate", Acta Mathematicae Applicatae Sinica,
English Series 40 (2024), 695–707, https://doi.org/10.1007/s10255-023-1078-y.
Preprint: https://doi.org/10.48550/arXiv.2205.15560, model (2), Lemma 3.1,
Theorem 4.1, Corollary 4.1 and Theorems 4.2–4.3. -/
public theorem_wanted uniform_persistence_explicit_bounds
    (P : Parameters) (hP : P.Positive) (hRc : 1 < Rc P)
    (θ η : ℝ) (hθ : 0 < θ) (hθη : θ < η) (hη : η < 1) :
    (∀ S E I A Q R : ℝ → ℝ,
      IsSolution P S E I A Q R → PositiveInitialData S E I A Q R →
        (ν P θ η : EReal) ≤ lowerLimit E ∧
        (P.Λ / (P.β * m P) : EReal) ≤ lowerLimit S ∧
        (v₁ P θ η : EReal) ≤ lowerLimit I ∧
        (v₂ P θ η : EReal) ≤ lowerLimit A ∧
        (vQ P θ η : EReal) ≤ lowerLimit Q ∧
        (vR P θ η : EReal) ≤ lowerLimit R) ∧
    UniformlyPersistent P

end

end WantedExt.Biology.SEIAQRUniformPersistenceWanted
