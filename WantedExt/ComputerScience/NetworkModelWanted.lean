/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Data.Matrix.Mul

@[expose] public section

namespace NetworkModel

/-- The load on a link is the sum of its routed source rates. -/
def load {S L : ℕ} (A : Matrix (Fin L) (Fin S) ℝ) (x : Fin S → ℝ)
    (l : Fin L) : ℝ :=
  Matrix.mulVec A x l

/-- The route of a source consists precisely of links with positive routing coefficient. -/
def route {S L : ℕ} (A : Matrix (Fin L) (Fin S) ℝ) (s : Fin S) : Set (Fin L) :=
  {l | 0 < A l s}

/-- Routing without load sharing has only zero and one as coefficients. -/
def NoLoadSharing {S L : ℕ} (A : Matrix (Fin L) (Fin S) ℝ) : Prop :=
  ∀ l s, A l s = 0 ∨ A l s = 1

/-- Feasible rate allocations have nonnegative rates and respect every link capacity. -/
def feasible {S L : ℕ} (A : Matrix (Fin L) (Fin S) ℝ) (c : Fin L → ℝ) :
    Set (Fin S → ℝ) :=
  {x | (∀ s, 0 ≤ x s) ∧ ∀ l, load A x l ≤ c l}

/-- A link is saturated when its load equals its capacity. -/
def Saturated {S L : ℕ} (A : Matrix (Fin L) (Fin S) ℝ) (c : Fin L → ℝ)
    (x : Fin S → ℝ) (l : Fin L) : Prop :=
  load A x l = c l

/-- **Network model and feasible rate allocations.** For finitely many sources and links,
strictly positive capacities and nonnegative real routing coefficients, the feasible set is
convex and is an intersection of finitely many closed linear half-spaces. If every source's
route is nonempty, it is bounded and is the convex hull of finitely many allocations. It
contains an allocation with every source rate strictly positive. A source with empty route
can be assigned any nonnegative rate in any feasible allocation without changing link loads.
The finite index sets may be empty. `NoLoadSharing` is the binary-routing specialization;
the general routing coefficients need not be binary.

Source: J.-Y. Le Boudec, *Rate adaptation, congestion control and fairness: a tutorial*,
EPFL, version of 1 November 2021, §1.2.1, paragraph “Network model”. -/
theorem_wanted feasible_geometry {S L : ℕ} (A : Matrix (Fin L) (Fin S) ℝ)
    (c : Fin L → ℝ) (_hc : ∀ l, 0 < c l) (_hA : ∀ l s, 0 ≤ A l s) :
    Convex ℝ (feasible A c) ∧
    (∃ (m : ℕ) (f : Fin m → (Fin S → ℝ) →ₗ[ℝ] ℝ) (b : Fin m → ℝ),
      feasible A c = ⋂ i, {x | f i x ≤ b i}) ∧
    ((∀ s, (route A s).Nonempty) →
      Bornology.IsBounded (feasible A c) ∧
        ∃ V : Finset (Fin S → ℝ), feasible A c = convexHull ℝ (V : Set (Fin S → ℝ))) ∧
    (∃ x ∈ feasible A c, ∀ s, 0 < x s) ∧
    (∀ s, route A s = ∅ → ∀ x ∈ feasible A c, ∀ r : ℝ, 0 ≤ r →
      Function.update x s r ∈ feasible A c ∧
        ∀ l, load A (Function.update x s r) l = load A x l)

end NetworkModel
