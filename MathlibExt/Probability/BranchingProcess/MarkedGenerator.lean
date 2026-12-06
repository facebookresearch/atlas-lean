/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Multiset
public import Mathlib.Basic.NNReal.Basic
public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary branching on finite marked configurations

At a fixed time, an occurrence of `(k,x)` has two possible jumps: erase that occurrence,
then insert two copies of `(k+1,x)` (split), or insert nothing (death). `generator` acts on
arbitrary configuration observables. Its restriction to sums of single-particle tests is
again additive. Selecting a generation gives two different boundary and interior formulas.
Ignoring generations gives the total reaction rate `b-d` without an infinite telescoping sum.

The spatial input acts on **tests**, not densities. We use a centered coordinate section:
the observable with one particle inserted at a variable mark, minus its value with that
particle absent. For a conservative linear motion this subtraction of a constant does not
change its generator. No assertion that an arbitrary spatial operator generates a process is
needed for the finite algebra. `gradientMotion` gives the backward differential expression
for noise amplitude `√τ`; its formal adjoint on densities is
`p ↦ div (p ∇Ψ) + (τ/2) Δp`, not the operator applied here to a test.

Reference: Ventre et al., doi:10.1007/s00285-026-02375-5, §3.1, Proposition 5 (reaction terms).
-/

@[expose] public section

open Multiset
open scoped NNReal

namespace MathlibExt.Probability.MarkedBranching

variable {E V : Type*}

/-- An unordered finite collection of generation-mark pairs, with repetitions. -/
abbrev Config (E : Type*) := Multiset (ℕ × E)

/-- The pairing of a configuration `η` with a test `f`: `∑_{p ∈ η} f p`, counting every
occurrence. -/
def sumAtoms [AddCommMonoid V] (f : ℕ × E → V) (η : Config E) : V := (η.map f).sum

@[simp] theorem sumAtoms_zero [AddCommMonoid V] (f : ℕ × E → V) : sumAtoms f 0 = 0 := by
  simp [sumAtoms]

@[simp] theorem sumAtoms_singleton [AddCommMonoid V] (f : ℕ × E → V) (p : ℕ × E) :
    sumAtoms f {p} = f p := by simp [sumAtoms]

@[simp] theorem sumAtoms_cons [AddCommMonoid V] (f : ℕ × E → V) (p : ℕ × E) (η : Config E) :
    sumAtoms f (p ::ₘ η) = f p + sumAtoms f η := by simp [sumAtoms]

private lemma sumAtoms_congr [AddCommMonoid V] {f g : ℕ × E → V} (η : Config E)
    (h : ∀ p ∈ η, f p = g p) : sumAtoms f η = sumAtoms g η := by
  induction η using Multiset.induction_on with
  | empty => simp
  | cons a η ih =>
    rw [sumAtoms_cons, sumAtoms_cons, h a (by simp), ih (fun p hp => h p (by simp [hp]))]

theorem sumAtoms_add [AddCommMonoid V] (f g : ℕ × E → V) (η : Config E) :
    sumAtoms (fun p => f p + g p) η = sumAtoms f η + sumAtoms g η := by
  induction η using Multiset.induction_on with
  | empty => simp
  | cons a η ih => simp only [sumAtoms_cons, ih]; ac_rfl

/-- If `|f p| ≤ K` for every `p`, then `|∑_{p ∈ η} f p| ≤ |η| K` for every configuration `η`. -/
theorem abs_sumAtoms_le {f : ℕ × E → ℝ} {K : ℝ} (hf : ∀ p, |f p| ≤ K) (η : Config E) :
    |sumAtoms f η| ≤ (η.card : ℝ) * K := by
  induction η using Multiset.induction_on with
  | empty => simp
  | cons a η ih =>
    simp only [sumAtoms_cons, Multiset.card_cons, Nat.cast_succ, add_mul, one_mul]
    exact (abs_add_le _ _).trans ((add_le_add (hf a) ih).trans_eq (add_comm ..))

/-- The configuration generator at frozen rates: for `F` and `η`, the sum over the occurrences
`p = (k, x)` of `η`, with `rest = η - {p}` and `child = (k + 1, x)`, of
`A (y ↦ F ((k, y) + rest) - F rest) x + b x (F (child + child + rest) - F η) + d x (F rest - F η)`.
The motion term matches the usual generator when `A` sends constants to `0`. -/
noncomputable def generator (A : (E → ℝ) → E → ℝ) (b d : E → ℝ≥0) (F : Config E → ℝ)
    (η : Config E) : ℝ := by
  classical
  exact sumAtoms (fun p =>
    let rest := η.erase p
    let child := (p.1 + 1, p.2)
    A (fun y => F ((p.1, y) ::ₘ rest) - F rest) p.2 +
      (b p.2 : ℝ) * (F (child ::ₘ child ::ₘ rest) - F η) +
      (d p.2 : ℝ) * (F rest - F η)) η

/-- The single-particle drift of an additive test `f` at `p = (k, x)`:
`A (y ↦ f (k, y)) x + 2 b x f (k + 1, x) - (b x + d x) f p`. Both children keep their parent's
mark and move to generation `k + 1`. -/
noncomputable def drift (A : (E → ℝ) → E → ℝ) (b d : E → ℝ≥0) (f : ℕ × E → ℝ)
    (p : ℕ × E) : ℝ :=
  A (fun y => f (p.1, y)) p.2 + 2 * (b p.2 : ℝ) * f (p.1 + 1, p.2) -
    ((b p.2 : ℝ) + d p.2) * f p

/-- **Generator on additive tests.** For every test `f` and configuration `η`,
`generator A b d (sumAtoms f) η = sumAtoms (drift A b d f) η`. -/
theorem generator_sumAtoms (A : (E → ℝ) → E → ℝ) (b d : E → ℝ≥0) (f : ℕ × E → ℝ)
    (η : Config E) : generator A b d (sumAtoms f) η = sumAtoms (drift A b d f) η := by
  classical
  unfold generator
  apply sumAtoms_congr
  intro p hp
  have hrest : f p + sumAtoms f (η.erase p) = sumAtoms f η :=
    (sumAtoms_cons f p _).symm.trans (congrArg (sumAtoms f) (Multiset.cons_erase hp))
  simp only [sumAtoms_cons, add_sub_cancel_right, drift]
  rw [← hrest]
  ring

/-- The test supported on generation `m`: `atGen m θ (k, x) = θ x` if `k = m`, and `0`
otherwise. -/
def atGen [Zero V] (m : ℕ) (θ : E → V) (p : ℕ × E) : V := if p.1 = m then θ p.2 else 0

/-- If `A` sends the zero function to `0`, then
`drift A b d (atGen 0 θ) = atGen 0 (A θ − (b + d) θ)`: generation zero receives no incoming
particles. -/
theorem drift_zero (A : (E → ℝ) → E → ℝ) (hA : A (fun _ => 0) = fun _ => 0)
    (b d : E → ℝ≥0) (θ : E → ℝ) (p : ℕ × E) :
    drift A b d (atGen 0 θ) p = atGen 0 (fun x => A θ x - ((b x : ℝ) + d x) * θ x) p := by
  obtain ⟨k, x⟩ := p
  cases k <;> simp [drift, atGen, hA]

/-- If `A` sends the zero function to `0`, then
`drift A b d (atGen (m + 1) θ) = atGen (m + 1) (A θ − (b + d) θ) + atGen m (2 b θ)`: only
generation `m` supplies inflow to generation `m + 1`. -/
theorem drift_succ (A : (E → ℝ) → E → ℝ) (hA : A (fun _ => 0) = fun _ => 0)
    (b d : E → ℝ≥0) (m : ℕ) (θ : E → ℝ) (p : ℕ × E) :
    drift A b d (atGen (m+1) θ) p =
      atGen (m+1) (fun x => A θ x - ((b x : ℝ) + d x) * θ x) p +
      atGen m (fun x => 2 * (b x : ℝ) * θ x) p := by
  obtain ⟨k, x⟩ := p
  by_cases hk : k = m + 1
  · subst k; simp [drift, atGen]
  · by_cases hm : k = m
    · subst k; simp [drift, atGen, hA]
    · simp [drift, atGen, hA, hk, hm]

/-- For the generation-blind test `p ↦ θ p.2`, `drift A b d (p ↦ θ p.2) (k, x) = A θ x +
(b x − d x) θ x`. -/
theorem drift_total (A : (E → ℝ) → E → ℝ) (b d : E → ℝ≥0) (θ : E → ℝ) (p : ℕ × E) :
    drift A b d (fun q => θ q.2) p = A θ p.2 + ((b p.2 : ℝ) - d p.2) * θ p.2 := by
  unfold drift; ring

/-- The backward mark operator on `ℝⁿ` for drift `-∇Ψ` and covariance `τ I` per unit time:
`θ ↦ -∇Ψ · ∇θ + (τ/2) Δθ`, with `Δθ = div ∇θ`. This is the differential expression on smooth
tests, not an identification of an SDE law. -/
noncomputable def gradientMotion {n : ℕ} (τ : ℝ≥0) (Ψ θ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  -(∑ i, FokkerPlanck.pderiv i Ψ x * FokkerPlanck.pderiv i θ x) +
    (τ : ℝ) / 2 * FokkerPlanck.divergence (FokkerPlanck.grad θ) x

/-- Constant mark tests have zero spatial drift. -/
@[simp] theorem gradientMotion_const {n : ℕ} (τ : ℝ≥0) (Ψ : (Fin n → ℝ) → ℝ) (c : ℝ) :
    gradientMotion τ Ψ (fun _ => c) = fun _ => 0 := by
  funext x
  simp [gradientMotion, FokkerPlanck.grad, FokkerPlanck.divergence, FokkerPlanck.pderiv]

end MathlibExt.Probability.MarkedBranching
