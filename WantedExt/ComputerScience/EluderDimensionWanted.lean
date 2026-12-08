/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ENat.Lattice

open scoped Topology

universe u

namespace Cslib.MachineLearning.EluderDimension

/-- An action `a` is `ε`-dependent on a list `xs` of actions with respect to `F` when every two
functions `f, g ∈ F` whose disagreement on `xs` is small, `√(∑_{x ∈ xs} (f x - g x)²) ≤ ε`, also
satisfy `|f a - g a| ≤ ε`. -/
public def Dependent {A : Type u} (F : Set (A → ℝ)) (ε : ℝ) (xs : List A) (a : A) : Prop :=
  ∀ f ∈ F, ∀ g ∈ F,
    Real.sqrt ((xs.map fun x ↦ (f x - g x) ^ 2).sum) ≤ ε → |f a - g a| ≤ ε

/-- Independence is the negation of dependence. -/
public def Independent {A : Type u} (F : Set (A → ℝ)) (ε : ℝ) (xs : List A) (a : A) : Prop :=
  ¬Dependent F ε xs a

/-- A list of actions is admissible at tolerance `ε` when there is one shared tolerance `ε' ≥ ε`
at which each element is `ε'`-independent of its predecessors. -/
public def Admissible {A : Type u} (F : Set (A → ℝ)) (ε : ℝ) (xs : List A) : Prop :=
  ∃ ε' : ℝ, ε ≤ ε' ∧
    ∀ i : Fin xs.length, Independent F ε' (xs.take i.val) (xs.get i)

/-- The `ε`-Eluder dimension of `F`: the supremum, in the extended naturals, of the lengths of the
finite lists of actions admissible for `F` at `ε`. It is `⊤` when these lengths are unbounded.
The definition accepts any real `ε`. -/
public noncomputable def eluderDimension {A : Type u} (F : Set (A → ℝ)) (ε : ℝ) : ℕ∞ :=
  sSup {n | ∃ xs : List A, Admissible F ε xs ∧ n = (xs.length : ℕ∞)}

/-- **Linear Eluder dimension.** For functions represented by inner products in `d` dimensions,
with Euclidean feature norms at most `L` and parameter norms at most `S`, the Eluder dimension
is finite at every positive tolerance and is `O(d * log(1 / ε))` as `ε` tends to zero from above.
The implied constant may depend on `L` and `S`, but is uniform in the action type, dimension,
feature map and function class. The eventual neighborhood may depend on these data.
Finiteness is stated separately so that `ENat.toNat` cannot hide infinite dimension.

Sources: D. Russo and B. Van Roy, *Learning to Optimize via Posterior Sampling*, Mathematics
of Operations Research 39 (2014), arXiv:1301.2609, Definitions 2–3 and Example 7; C. Jin, Q. Liu
and S. Miryoosefi, *Bellman Eluder Dimension: New Rich Classes of RL Problems, and
Sample-Efficient Algorithms*, NeurIPS (2021), arXiv:2102.00815, Definitions 4–5. -/
public theorem_wanted eluderDimension_linear (L S : ℝ) (hL : 0 ≤ L) (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : Type u) (d : ℕ) (φ : A → EuclideanSpace ℝ (Fin d)) (F : Set (A → ℝ))
        (hφ : ∀ a, ‖φ a‖ ≤ L)
        (hF : ∀ f ∈ F, ∃ ρ : EuclideanSpace ℝ (Fin d),
          ‖ρ‖ ≤ S ∧ ∀ a, f a = inner ℝ (φ a) ρ),
        (∀ ε : ℝ, 0 < ε → eluderDimension F ε < ⊤) ∧
        Asymptotics.IsBigOWith C (𝓝[>] (0 : ℝ))
          (fun ε : ℝ ↦ ((eluderDimension F ε).toNat : ℝ))
          (fun ε : ℝ ↦ (d : ℝ) * Real.log (1 / ε))

end Cslib.MachineLearning.EluderDimension
