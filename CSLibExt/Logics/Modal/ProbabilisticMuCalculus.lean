/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Order.FixedPoints
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Denotational semantics of the probabilistic modal μ-calculus

A labelled transition relates a state to a discrete probability distribution. Modalities
range over those distributions; their values at a distribution are expectations, not
Boolean tests on its support. Fixed points live in the pointwise lattice of truth degrees.

Source: M. Mio, *On the Equivalence of Game and Denotational Semantics for the Probabilistic
μ-Calculus*, Logical Methods in Computer Science 8(2:7), 2012, Definitions 2.1, 2.2 and 3.4.
-/

@[expose] public section

namespace Cslib.Modal.ProbabilisticMuCalculus

open scoped ENNReal

/-- Quantitative truth degrees. The interval in the extended nonnegative reals below `1`
contains only finite values, hence is precisely the real unit interval. -/
abbrev Degree := Set.Iic (1 : ℝ≥0∞)

/-- Labelled positive μ-calculus syntax. Under either binder, index `0` refers to its bound
variable, and the previous free indices shift by one. -/
inductive Formula (Label : Type*) where
  | var (index : ℕ)
  | conj (left right : Formula Label)
  | disj (left right : Formula Label)
  | box (label : Label) (body : Formula Label)
  | diamond (label : Label) (body : Formula Label)
  | mu (body : Formula Label)
  | nu (body : Formula Label)

variable {State Label : Type*}

/-- Discrete probabilistic labelled transition systems on arbitrary state spaces. Each
label and state specifies a set of transitions to probability distributions, with no
branching bound; countability of the label set is independent of the state space. -/
structure PLTS (State Label : Type*) [Countable Label] where
  transitions : Label → State → Set (PMF State)

/-- `expectation d f` is the sum `∑' s, d s * (f s : ℝ≥0∞)` in the extended nonnegative
reals. It is at most `1`: each `f s` is at most `1` and the masses `d s` sum to `1`. -/
noncomputable def expectation (d : PMF State) : (State → Degree) →o Degree where
  toFun f := ⟨∑' s, d s * (f s : ℝ≥0∞), calc
    ∑' s, d s * (f s : ℝ≥0∞) ≤ ∑' s, d s := tsum_le_tsum fun s ↦ by
      simpa only [mul_one] using mul_le_mul_right (f s).property (d s)
    _ = 1 := d.tsum_coe⟩
  monotone' f g h := by
    change (∑' s, d s * (f s : ℝ≥0∞)) ≤ ∑' s, d s * (g s : ℝ≥0∞)
    exact tsum_le_tsum fun s ↦ mul_le_mul_right (show (f s : ℝ≥0∞) ≤ g s from h s) (d s)

/-- Extending a de Bruijn environment under a binder: index zero denotes the newly bound
value and successors look up their predecessors in the outer environment. -/
def extend {α : Type*} (ρ : ℕ → α) (x : α) : ℕ → α
  | 0 => x
  | n + 1 => ρ n

/-- If `ρ ≤ σ` pointwise and `x ≤ y`, then `extend ρ x ≤ extend σ y` pointwise:
index zero compares the new values, and each successor index compares the old values. -/
theorem extend_mono {α : Type*} [Preorder α] {ρ σ : ℕ → α} {x y : α}
    (h : ρ ≤ σ) (hxy : x ≤ y) : extend ρ x ≤ extend σ y := by
  rintro (_ | n)
  · exact hxy
  · exact h n

/-- Freeze the outer environment of a binder and vary just its bound variable. -/
def bindBody {α : Type*} [CompleteLattice α] (f : (ℕ → α) →o α) (ρ : ℕ → α) : α →o α :=
  ⟨fun x ↦ f (extend ρ x), fun _ _ h ↦ f.mono (extend_mono le_rfl h)⟩

/-- `denote M f ρ` assigns a truth degree in `[0, 1]` to each state. Its clauses are:

- `var n` reads the assignment `ρ n`. `conj f g` takes the pointwise minimum (`⊓`) of
  the two denotations, and `disj f g` takes their pointwise maximum (`⊔`).
- At a state `s`, `diamond a f` takes the supremum in `[0, 1]` of `expectation d (denote M f ρ)`
  over all `d ∈ M.transitions a s`; `box a f` takes the infimum of the same expectations.
  If there are no such transitions, the diamond has value `0` and the box has value `1`.
- `mu f` takes the least fixed point of `x ↦ denote M f (extend ρ x)` on state valuations
  ordered pointwise. `nu f` takes the greatest fixed point of the same map. -/
noncomputable def denote [Countable Label] (M : PLTS State Label) :
    Formula Label → (ℕ → State → Degree) →o (State → Degree)
  | .var n => ⟨fun ρ ↦ ρ n, fun _ _ h ↦ h n⟩
  | .conj f g => denote M f ⊓ denote M g
  | .disj f g => denote M f ⊔ denote M g
  | .box a f => ⟨fun ρ s ↦ ⨅ d : M.transitions a s, expectation d.val (denote M f ρ),
      fun _ _ h _ ↦ iInf_mono fun d ↦ (expectation d.val).mono ((denote M f).mono h)⟩
  | .diamond a f => ⟨fun ρ s ↦ ⨆ d : M.transitions a s, expectation d.val (denote M f ρ),
      fun _ _ h _ ↦ iSup_mono fun d ↦ (expectation d.val).mono ((denote M f).mono h)⟩
  | .mu f => ⟨fun ρ ↦ (bindBody (denote M f) ρ).lfp,
      fun _ _ h ↦ OrderHom.lfp.mono fun _ ↦ (denote M f).mono (extend_mono h le_rfl)⟩
  | .nu f => ⟨fun ρ ↦ (bindBody (denote M f) ρ).gfp,
      fun _ _ h ↦ OrderHom.gfp.mono fun _ ↦ (denote M f).mono (extend_mono h le_rfl)⟩

/-- Unfolding a least fixed point interprets its body with that fixed point assigned to
variable zero. -/
theorem denote_mu [Countable Label] (M : PLTS State Label) (ρ : ℕ → State → Degree)
    (f : Formula Label) : denote M (.mu f) ρ = denote M f (extend ρ (denote M (.mu f) ρ)) :=
  (bindBody (denote M f) ρ).map_lfp.symm

/-- Unfolding a greatest fixed point interprets its body with that fixed point assigned to
variable zero. -/
theorem denote_nu [Countable Label] (M : PLTS State Label) (ρ : ℕ → State → Degree)
    (f : Formula Label) : denote M (.nu f) ρ = denote M f (extend ρ (denote M (.nu f) ρ)) :=
  (bindBody (denote M f) ρ).map_gfp.symm

end Cslib.Modal.ProbabilisticMuCalculus
