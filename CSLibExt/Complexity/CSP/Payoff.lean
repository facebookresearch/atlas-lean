/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Generalized constraint satisfaction problems with payoff functions

A finite family of $k$-ary payoffs on a nonempty alphabet of size $q$ takes values in $[0,1]$.
An instance on a finite variable type is a probability distribution over pairs of a payoff
index and an ordered scope (which may repeat variables). Its objective is the expected payoff,
maximized over all assignments. Max-$P$ uses one predicate, with each constraint choosing
independent cyclic shifts for the argument positions. These shifts are absorbed into the
finite family of payoff functions.

## References

* Prasad Raghavendra, *Optimal Algorithms and Inapproximability Results for Every CSP?*,
  STOC 2008, pp. 245–254, §3.1, Definitions 3.1–3.2. We use the fixed-arity, nonnegative
  maximization setting.
* Prasad Raghavendra and David Steurer, *How to Round Any CSP*, FOCS 2009, pp. 586–594, §1.
* Per Austrin and Elchanan Mossel, *Approximation Resistant Predicates From Pairwise
  Independence*, CCC 2008, §1 (the cyclic-shift convention for literals).
-/

public section

namespace Cslib.Complexity.CSP

open scoped BigOperators

/-- **Generalized CSP instance** (Raghavendra, STOC 2008, §3.1, Definitions 3.1–3.2,
in the fixed-arity, nonnegative maximization setting). For a positive alphabet size `q`,
arity `k`, finite variables `V`, and finite payoff indices `Λ`, an instance specifies the
indexed family of payoffs `(Fin k → Fin q) → [0,1]` and a probability mass function on pairs
of a payoff index and a `k`-tuple of variables. Scopes are ordered and repetitions are allowed.
A constraint type with no elements admits no instance, since the masses must sum to one. -/
structure PayoffInstance (q k : ℕ) (V Λ : Type*) [NeZero q] [Fintype V] [Fintype Λ] where
  /-- The payoff function assigned to each index. -/
  payoff : Λ → (Fin k → Fin q) → Set.Icc (0 : ℝ) 1
  /-- The constraint law: a random payoff index paired with a scope. -/
  constraints : PMF (Λ × (Fin k → V))

namespace PayoffInstance

variable {q k : ℕ} {V Λ : Type*} [NeZero q] [Fintype V] [Fintype Λ]

/-- **Assignment value.** The expected payoff of `x`, under the instance's constraint law:
each `(i, v)` contributes its mass times the payoff of `i` at the tuple `x ∘ v`.
See Raghavendra, STOC 2008, Definition 3.2. -/
noncomputable def value (I : PayoffInstance q k V Λ) (x : V → Fin q) : ℝ :=
  ∑' c, (I.constraints c).toReal * (I.payoff c.1 (x ∘ c.2)).val

/-- **Finite weighted sum for assignment value.** Sum the mass times the payoff over all
constraints, including zero-mass constraints. -/
theorem value_eq_sum (I : PayoffInstance q k V Λ) (x : V → Fin q) :
    I.value x = ∑ c, (I.constraints c).toReal * (I.payoff c.1 (x ∘ c.2)).val :=
  tsum_fintype _

/-- **Optimal value.** The maximum expected payoff over all assignments. The assignment space
is finite and nonempty because `q > 0`; when `V` is empty there is one assignment.
See Raghavendra, STOC 2008, Definition 3.2. -/
noncomputable def optimum (I : PayoffInstance q k V Λ) : ℝ := by
  classical
  exact Finset.univ.sup' Finset.univ_nonempty I.value

/-- **Characterization of the optimum.** The optimal value is the greatest element of the
range of assignment values; in particular it is attained. -/
theorem isGreatest_optimum (I : PayoffInstance q k V Λ) :
    IsGreatest (Set.range I.value) I.optimum := by
  classical
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
    Finset.univ_nonempty I.value
  refine ⟨⟨x, hx.symm⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact Finset.le_sup' I.value (Finset.mem_univ y)

open Classical in
/-- **Max-`P` as a generalized CSP.** Each constraint chooses a scope and one shift in
`Fin q` for each argument of a single predicate `P`. Apply the shifts by addition modulo `q`
and pay one for membership in `P`, zero otherwise. The supplied probability mass function
allows arbitrary weights and correlations between literal patterns and scopes. -/
noncomputable def ofMaxP (P : Set (Fin k → Fin q))
    (w : PMF ((Fin k → Fin q) × (Fin k → V))) :
    PayoffInstance q k V (Fin k → Fin q) where
  payoff a y := if (fun j => y j + a j) ∈ P then ⟨1, by simp⟩ else ⟨0, by simp⟩
  constraints := w

open Classical in
/-- **Max-`P` value.** The expected payoff equals the total mass of constraints whose
shifted tuple of assigned values lies in `P`. -/
theorem value_ofMaxP (P : Set (Fin k → Fin q))
    (w : PMF ((Fin k → Fin q) × (Fin k → V))) (x : V → Fin q) :
    (ofMaxP P w).value x = ∑ c with (fun j => x (c.2 j) + c.1 j) ∈ P, (w c).toReal := by
  rw [value_eq_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : (fun j => x (c.2 j) + c.1 j) ∈ P <;> simp [ofMaxP, Function.comp_def, h]

end PayoffInstance

end Cslib.Complexity.CSP
