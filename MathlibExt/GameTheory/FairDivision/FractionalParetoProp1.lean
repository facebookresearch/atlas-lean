/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import MathlibExt.GameTheory.FairDivision.Indivisible
import Mathlib.Tactic.Linarith

/-!
# Fractional Pareto optimality and weighted PROP1

Agents form a type `ι` and items a finite type `γ`. Utilities `v : ι → γ → ℝ` are additive and
of arbitrary sign: an item can be a good for one agent (`0 < v i o`) and a chore for another
(`v j o < 0`). A complete allocation `A : γ → ι` gives each item to one agent. A fractional
allocation `x : γ → Convexity.StdSimplex ℝ ι` splits each item `o` among the agents, giving
agent `i` the fraction `(x o).weights i`.

* `IsFractionallyParetoOptimal`: no fractional allocation Pareto improves a complete allocation.
  `IsFractionallyParetoOptimal.isParetoOptimal` derives Pareto optimality.
* `IsWeightedPROP1`: proportionality up to one item for entitlements `w : ι → ℝ`.
  `isWeightedPROP1_iff` restricts the added item to goods and the removed item to chores.

## References

* [H. Aziz, H. Moulin, F. Sandomirskiy, *A polynomial-time algorithm for computing a Pareto
  optimal and almost proportional allocation*][aziz2020pareto]
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.GameTheory.FairDivision.Indivisible

variable {ι γ : Type*}

/-- **Fractional Pareto optimality for utilities of any sign.** Agents form a type $\iota$ and items
a finite type $\gamma$, and agent $i$ values item $o$ at $v_i(o) \in \mathbb{R}$, of any sign. A
complete allocation $A : \gamma \to \iota$ gives agent $i$ the bundle $A_i = \{o : A(o) = i\}$, of
utility $v_i(A_i) = \sum_{o \in A_i} v_i(o)$. A fractional allocation $x$ gives agent $i$ the
fraction $x_{io}$ of each item $o$: for each item the fractions are nonnegative, finitely many of
them are nonzero, and they sum to $1$ over the agents. Agent $i$'s utility for $x$ is
$\sum_{o \in \gamma} x_{io} v_i(o)$. The allocation $A$ is fractionally Pareto optimal when no
fractional allocation $x$ has $v_i(A_i) \le \sum_{o \in \gamma} x_{io} v_i(o)$ for every agent $i$
with strict inequality for some agent $i$.

Source: [H. Aziz, H. Moulin, F. Sandomirskiy, *A polynomial-time algorithm for computing a
Pareto optimal and almost proportional allocation* (§2, numbered as in
arXiv:1909.00740v2)][aziz2020pareto]. -/
def IsFractionallyParetoOptimal [Fintype γ] [DecidableEq ι] (v : ι → γ → ℝ) (A : γ → ι) :
    Prop :=
  ¬ ∃ x : γ → Convexity.StdSimplex ℝ ι,
    (∀ i, value v A i ≤ ∑ o, (x o).weights i * v i o) ∧
      ∃ i, value v A i < ∑ o, (x o).weights i * v i o

/-- **Fractional Pareto optimality implies Pareto optimality.** Let agents form a type $\iota$ and
items a finite type $\gamma$, with utilities $v_i(o) \in \mathbb{R}$. If a complete allocation
$A : \gamma \to \iota$ is fractionally Pareto optimal for $v$, as defined above, then it is Pareto
optimal for $v$: no complete allocation $B : \gamma \to \iota$ has $v_i(A_i) \le v_i(B_i)$ for every
agent $i$ with strict inequality for some agent $i$, where $A_i$ and $B_i$ are the sets of items
that $A$ and $B$ give to agent $i$ and $v_i(S) = \sum_{o \in S} v_i(o)$.

Source: [H. Aziz, H. Moulin, F. Sandomirskiy, *A polynomial-time algorithm for computing a
Pareto optimal and almost proportional allocation* (§2, numbered as in
arXiv:1909.00740v2)][aziz2020pareto]. -/
theorem IsFractionallyParetoOptimal.isParetoOptimal [Fintype γ] [DecidableEq ι]
    {v : ι → γ → ℝ} {A : γ → ι} (h : IsFractionallyParetoOptimal v A) :
    IsParetoOptimal v A := by
  rintro ⟨B, hle, i, hlt⟩
  have hB (j : ι) :
      ∑ o, (Convexity.StdSimplex.single (R := ℝ) (B o)).weights j * v j o = value v B j := by
    simp [value, bundleValue, bundle, Finset.sum_filter, Finsupp.single_apply]
  exact h ⟨fun o => .single (B o), fun j => (hle j).trans_eq (hB j).symm,
    i, hlt.trans_eq (hB i).symm⟩

/-- **Weighted PROP1.** Agents form a type $\iota$ and items a finite type $\gamma$. Agent $i$
values item $o$ at $v_i(o) \in \mathbb{R}$, of any sign, and a set $S$ of items at
$v_i(S) = \sum_{o \in S} v_i(o)$. For entitlements
$w : \iota \to \mathbb{R}$, a complete allocation $A : \gamma \to \iota$, giving agent $i$ the
bundle $A_i = \{o : A(o) = i\}$, is weighted PROP1 when every agent $i$, with
share $w_i \, v_i(\gamma)$ for the set $\gamma$ of all items, satisfies one of the following:
$w_i \, v_i(\gamma) \le v_i(A_i)$;
$w_i \, v_i(\gamma) \le v_i(A_i) + v_i(o)$ for some item $o \notin A_i$;
$w_i \, v_i(\gamma) \le v_i(A_i) - v_i(o)$ for some item $o \in A_i$.

Source: [H. Aziz, H. Moulin, F. Sandomirskiy, *A polynomial-time algorithm for computing a
Pareto optimal and almost proportional allocation* (§2, numbered as in
arXiv:1909.00740v2)][aziz2020pareto]. -/
def IsWeightedPROP1 [Fintype γ] [DecidableEq ι] (v : ι → γ → ℝ) (w : ι → ℝ) (A : γ → ι) :
    Prop :=
  ∀ i, w i * bundleValue v i Finset.univ ≤ value v A i ∨
    (∃ o ∉ bundle A i, w i * bundleValue v i Finset.univ ≤ value v A i + v i o) ∨
      ∃ o ∈ bundle A i, w i * bundleValue v i Finset.univ ≤ value v A i - v i o

/-- **Weighted PROP1 adds a good or removes a chore.** Let agents form a type $\iota$ and items
a finite type $\gamma$, with utilities $v_i(o) \in \mathbb{R}$, $v_i(S) = \sum_{o \in S} v_i(o)$,
and entitlements $w : \iota \to \mathbb{R}$. A complete allocation $A : \gamma \to \iota$, giving
agent $i$ the bundle $A_i$, is weighted PROP1, as defined above, if and only if every agent $i$,
with share $w_i \, v_i(\gamma)$ for the set $\gamma$ of all items, satisfies one of the
following: $w_i \, v_i(\gamma) \le v_i(A_i)$;
$w_i \, v_i(\gamma) \le v_i(A_i \cup \{o\})$ for some item $o \notin A_i$ with $v_i(o) > 0$;
$w_i \, v_i(\gamma) \le v_i(A_i \setminus \{o\})$ for some item $o \in A_i$ with $v_i(o) < 0$.

Source: derived here, for weighted PROP1 as defined in [H. Aziz, H. Moulin, F. Sandomirskiy,
*A polynomial-time algorithm for computing a Pareto optimal and almost proportional allocation*
(§2, p. 3, numbered as in arXiv:1909.00740v2)][aziz2020pareto]. -/
theorem isWeightedPROP1_iff [Fintype γ] [DecidableEq ι] [DecidableEq γ] {v : ι → γ → ℝ}
    {w : ι → ℝ} {A : γ → ι} :
    IsWeightedPROP1 v w A ↔ ∀ i, w i * bundleValue v i Finset.univ ≤ value v A i ∨
      (∃ o ∉ bundle A i, 0 < v i o ∧
        w i * bundleValue v i Finset.univ ≤ bundleValue v i (insert o (bundle A i))) ∨
      ∃ o ∈ bundle A i, v i o < 0 ∧
        w i * bundleValue v i Finset.univ ≤ bundleValue v i ((bundle A i).erase o) := by
  refine forall_congr' fun i => ?_
  have hins (o : γ) (ho : o ∉ bundle A i) :
      bundleValue v i (insert o (bundle A i)) = value v A i + v i o := by
    rw [bundleValue, Finset.sum_insert ho, add_comm]
    rfl
  have hers (o : γ) (ho : o ∈ bundle A i) :
      bundleValue v i ((bundle A i).erase o) = value v A i - v i o := by
    rw [bundleValue, Finset.sum_erase_eq_sub ho]
    rfl
  constructor
  · rintro (h | ⟨o, ho, h⟩ | ⟨o, ho, h⟩)
    · exact Or.inl h
    · by_cases hpos : 0 < v i o
      · exact Or.inr (Or.inl ⟨o, ho, hpos, by rwa [hins o ho]⟩)
      · exact Or.inl (by linarith [not_lt.mp hpos])
    · by_cases hneg : v i o < 0
      · exact Or.inr (Or.inr ⟨o, ho, hneg, by rwa [hers o ho]⟩)
      · exact Or.inl (by linarith [not_lt.mp hneg])
  · rintro (h | ⟨o, ho, -, h⟩ | ⟨o, ho, -, h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨o, ho, by rwa [hins o ho] at h⟩)
    · exact Or.inr (Or.inr ⟨o, ho, by rwa [hers o ho] at h⟩)

end MathlibExt.GameTheory.FairDivision.Indivisible
