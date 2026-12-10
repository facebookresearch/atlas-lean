/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.ModelTheory.Syntax

/-!
# Nondeterministic logical matrices

A matrix assigns a nonempty set of possible outputs to each connective application on
truth values. A valuation assigns one value to each formula, consistently with those
sets. In particular, repeated occurrences of the same formula share its value; they
are not evaluated by independent choices.

The signature is indexed by arity, including arity zero. We use Mathlib's terms over
the corresponding function-only language as propositional formulas. This file defines
consequence, theorem existence and equivalence and proves the extension property for
partial valuations. The cited paper fixes the variables to `ℕ`; our predicates name
the variable type explicitly, since changing it can change the decision problem.
This file does not assert complexity or decidability bounds.

## References

* C. Caleiro, P. Filipe, and S. Marcelino, *Equivalence of finite non-deterministic
  logical matrices is undecidable*, Studia Logica (2025),
  <https://doi.org/10.1007/s11225-025-10212-x>, arXiv:2412.14057v1, §§2.1–2.3.
-/

@[expose] public section

universe u v w w'

namespace Cslib.Logic

namespace NMatrix

/-- The function-only language whose function symbols are the propositional connectives. -/
abbrev language (S : ℕ → Type u) : FirstOrder.Language.{u, 0} where
  Functions := S
  Relations := fun _ => Empty

/-- Propositional formulas over `S` with variables `α`, represented as terms. -/
abbrev Formula (S : ℕ → Type u) (α : Type w) := (language S).Term α

end NMatrix

/-- A nondeterministic logical matrix with nonempty truth values and nonempty output sets. -/
structure NMatrix (S : ℕ → Type u) (V : Type v) where
  /-- There is at least one truth value. -/
  values_nonempty : Nonempty V
  /-- The designated truth values. -/
  designated : Set V
  /-- Possible outputs of a connective on the indicated argument tuple. -/
  outputs : ∀ {n : ℕ}, S n → (Fin n → V) → Set V
  /-- Every connective can be applied to every tuple of inputs. -/
  outputs_nonempty : ∀ {n : ℕ} (s : S n) (xs : Fin n → V), (outputs s xs).Nonempty

namespace NMatrix

variable {S : ℕ → Type u} {V : Type v} {W : Type w} {α : Type w'}

/-- A matrix is finite when its truth values and its whole arity-indexed signature are finite. -/
def IsFinite (_M : NMatrix S V) : Prop := Finite V ∧ Finite (Σ n, S n)

/-- A matrix is deterministic if every output set is a singleton. -/
def Deterministic (M : NMatrix S V) : Prop :=
  ∀ {n : ℕ} (s : S n) (xs : Fin n → V), ∃ y, M.outputs s xs = {y}

/-- A global assignment is a valuation if it respects the output set at every application. -/
def IsValuation (M : NMatrix S V) (f : Formula S α → V) : Prop :=
  ∀ {n : ℕ} (s : S n) (xs : Fin n → Formula S α),
    f (.func s xs) ∈ M.outputs s (fun i => f (xs i))

/-- A set of formulas is closed under immediate arguments of its applications. -/
def ArgumentClosed (A : Set (Formula S α)) : Prop :=
  ∀ {n : ℕ} (s : S n) (xs : Fin n → Formula S α), .func s xs ∈ A → ∀ i, xs i ∈ A

/-- An assignment is compatible on `A` if it respects the output set at applications in `A`.
For argument-closed `A` this depends only on the restriction of the assignment to `A`. -/
def IsPrevaluation (M : NMatrix S V) (A : Set (Formula S α))
    (f : Formula S α → V) : Prop :=
  ∀ {n : ℕ} (s : S n) (xs : Fin n → Formula S α),
    .func s xs ∈ A → f (.func s xs) ∈ M.outputs s (fun i => f (xs i))

private noncomputable def extend (M : NMatrix S V) (A : Set (Formula S α))
    (f : Formula S α → V) : Formula S α → V
  | .var i => f (.var i)
  | .func s xs => by
      classical
      exact if .func s xs ∈ A then f (.func s xs) else
        Classical.choose (M.outputs_nonempty s (fun i => extend M A f (xs i)))

/-- A compatible assignment on an argument-closed set extends to a global valuation.
The extension can preserve the given assignment even at variables outside that set. -/
theorem IsPrevaluation.exists_extension {M : NMatrix S V} {A : Set (Formula S α)}
    {f : Formula S α → V} (hf : M.IsPrevaluation A f) (hA : ArgumentClosed A) :
    ∃ g : Formula S α → V, M.IsValuation g ∧ Set.EqOn g f A ∧ ∀ i, g (.var i) = f (.var i) := by
  classical
  have hEq : Set.EqOn (extend M A f) f A := by
    intro t ht
    cases t with
    | var => rfl
    | func s xs => simp [extend, ht]
  refine ⟨extend M A f, ?_, hEq, fun _ => rfl⟩
  intro n s xs
  by_cases h : .func s xs ∈ A
  · have hargs : (fun i => extend M A f (xs i)) = (fun i => f (xs i)) :=
      funext fun i => hEq (hA s xs h i)
    rw [hEq h, hargs]
    exact hf s xs h
  · rw [extend.eq_def]
    dsimp only
    rw [ite_eq_right h]
    exact Classical.choose_spec (M.outputs_nonempty s (fun i => extend M A f (xs i)))

/-- Any choice of values for the variables extends to a valuation. -/
theorem exists_valuation (M : NMatrix S V) (x : α → V) :
    ∃ f : Formula S α → V, M.IsValuation f ∧ ∀ i, f (.var i) = x i := by
  let f : Formula S α → V
    | .var i => x i
    | .func _ _ => Classical.choice M.values_nonempty
  have hf : M.IsPrevaluation (∅ : Set (Formula S α)) f := by
    intro n s xs h
    exact (Set.notMem_empty _ h).elim
  obtain ⟨g, hg, _, hx⟩ := hf.exists_extension (fun _ _ h => (Set.notMem_empty _ h).elim)
  exact ⟨g, hg, hx⟩

/-- In a deterministic matrix, values on variables determine the entire valuation. -/
theorem Deterministic.valuation_eq {M : NMatrix S V} (hM : M.Deterministic)
    {f g : Formula S α → V} (hf : M.IsValuation f) (hg : M.IsValuation g)
    (h : ∀ i, f (.var i) = g (.var i)) : f = g := by
  funext t
  induction t with
  | var i => exact h i
  | func s xs ih =>
      have he : (fun i => f (xs i)) = (fun i => g (xs i)) := funext ih
      obtain ⟨y, hy⟩ := hM s (fun i => f (xs i))
      have h₁ := hf s xs
      have h₂ := hg s xs
      rw [hy] at h₁
      rw [← he, hy] at h₂
      exact (Set.mem_singleton_iff.mp h₁).trans (Set.mem_singleton_iff.mp h₂).symm

/-- Semantic consequence: every valuation designating the premises designates the conclusion. -/
def Entails (M : NMatrix S V) (Γ : Set (Formula S α)) (q : Formula S α) : Prop :=
  ∀ f, M.IsValuation f → (∀ p ∈ Γ, f p ∈ M.designated) → f q ∈ M.designated

/-- On an argument-closed set containing the sequent, consequence can be checked locally. -/
theorem entails_iff_forall_isPrevaluation (M : NMatrix S V)
    {A Γ : Set (Formula S α)} {q : Formula S α} (hA : ArgumentClosed A)
    (hΓ : Γ ⊆ A) (hq : q ∈ A) :
    M.Entails Γ q ↔
      ∀ f, M.IsPrevaluation A f → (∀ p ∈ Γ, f p ∈ M.designated) → f q ∈ M.designated := by
  constructor
  · intro h f hf hleft
    obtain ⟨g, hg, he, _⟩ := hf.exists_extension hA
    have hright := h g hg (fun p hp => he (hΓ hp) ▸ hleft p hp)
    rwa [he hq] at hright
  · intro h f hf hleft
    exact h f (fun s xs _ => hf s xs) hleft

/-- The matrix has a theorem if some formula over variables `α` follows from no premises.
The cited theorem-existence problem takes `α = ℕ`. If there are neither variables nor nullary
connectives, there are no formulas, so this predicate is false. -/
def HasTheorem (M : NMatrix S V) (α : Type w') : Prop :=
  ∃ q : Formula S α, M.Entails ∅ q

/-- Matrices of the same signature are equivalent over `α` if they induce the same consequence
relation on formulas with variables in `α`. The cited equivalence problem takes `α = ℕ`.
Equivalence over a finite variable type can be strictly weaker: conjunction and disjunction
have the same consequences with one variable but can be distinguished with two. -/
def Equivalent (M : NMatrix S V) (M' : NMatrix S W) (α : Type w') : Prop :=
  ∀ (Γ : Set (Formula S α)) (q : Formula S α), M.Entails Γ q ↔ M'.Entails Γ q

end NMatrix
end Cslib.Logic
