/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.BooleanFormula
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Lattice.Nat

/-! # The canonical minimum-size formal formula measure -/

@[expose] public section

namespace Cslib.Complexity.MinimumFormula

local notation "Table" n => (Fin n → Bool) → Bool

/-- **Gate count for formulas whose leaves are literals.**
For a Boolean formula on $n$ variables, count binary conjunctions and disjunctions, with
an input or its negation costing zero gates. Return no count for a constant leaf or a negation
other than a negated input. Each occurrence of a subformula is charged separately.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
web draft of 8 January 2007, §22.1, pp. 437–438, defines unit bounds for literals and uses
binary gates. This checker makes that size convention explicit on ordinary Boolean formulas. -/
def gateCost {n : ℕ} : BooleanFormula n → Option ℕ
  | .input _ | .not (.input _) => some 0
  | .and a b | .or a b => do return (← gateCost a) + (← gateCost b) + 1
  | _ => none

private abbrev Has {n : ℕ} (f : Table n) (k : ℕ) :=
  ∃ F : BooleanFormula n, gateCost F = some k ∧ ∀ x, F.eval x = f x

private theorem withAnd {n i j : ℕ} {a b : Table n} (ha : Has a i) (hb : Has b j) :
    Has (fun x => a x && b x) (i+j+1) := by
  obtain ⟨F,hF,eF⟩ := ha
  obtain ⟨G,hG,eG⟩ := hb
  exact ⟨.and F G, by simp [gateCost,hF,hG], fun x => by simp [BooleanFormula.eval,eF,eG]⟩

private theorem withOr {n i j : ℕ} {a b : Table n} (ha : Has a i) (hb : Has b j) :
    Has (fun x => a x || b x) (i+j+1) := by
  obtain ⟨F,hF,eF⟩ := ha
  obtain ⟨G,hG,eG⟩ := hb
  exact ⟨.or F G, by simp [gateCost,hF,hG], fun x => by simp [BooleanFormula.eval,eF,eG]⟩

private theorem lit {n : ℕ} (j : Fin n) : Has (fun x => x j) 0 ∧ Has (fun x => !(x j)) 0 :=
  ⟨⟨.input j,rfl,fun _ => rfl⟩,⟨.not (.input j),rfl,fun _ => rfl⟩⟩

private theorem constant (n : ℕ) (b : Bool) : Has (fun _ : Fin (n + 1) → Bool => b) 1 := by
  let i : Fin (n + 1) := 0
  cases b with
  | false => simpa using withAnd (lit i).1 (lit i).2
  | true => simpa using withOr (lit i).1 (lit i).2

private theorem row {n : ℕ} (u : Fin (n + 1) → Bool) : ∃ k, Has (fun x => decide (x = u)) k := by
  classical
  have pieces (s : Finset (Fin (n + 1))) : ∃ k, Has (fun x => decide (∀ j ∈ s, x j = u j)) k := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by simpa using constant n true⟩
    | @insert j s _ ih =>
      obtain ⟨k,hk⟩ := ih
      have hj : Has (fun x => decide (x j = u j)) 0 := by
        cases u j <;> simp [lit]
      obtain ⟨F,hF,eF⟩ := withAnd hj hk
      exact ⟨_,F,hF,fun x => by rw [eF]; simp⟩
  obtain ⟨k,F,hF,eF⟩ := pieces Finset.univ
  refine ⟨k,F,hF,fun x => ?_⟩
  simpa [funext_iff] using eF x

private theorem total {n : ℕ} (f : Table(n + 1)) : ∃ k, Has f k := by
  classical
  have disj (s : Finset (Fin (n + 1) → Bool)) : ∃ k, Has (fun x => decide (x ∈ s)) k := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by simpa using constant n false⟩
    | @insert y s _ ih =>
      obtain ⟨i,hi⟩ := row y
      obtain ⟨j,hj⟩ := ih
      obtain ⟨F,hF,eF⟩ := withOr hi hj
      exact ⟨_,F,hF,fun x => by rw [eF]; simp⟩
  obtain ⟨k,F,hF,eF⟩ := disj (Finset.univ.filter fun x => f x)
  exact ⟨k,F,hF,fun x => by simpa using eF x⟩

/-- **The canonical formula measure from minimum gate size.**
For a truth table on $n+1$ bits, take the least possible number of binary gates in a formula
representing it and add one. Only positive or negative input literals may be leaves. The
positive input width guarantees that even constant functions can be represented without
allowing constant leaves. This is a minimum over trees, not over circuits with sharing.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
web draft of 8 January 2007, §22.1, equation (1), p. 438, gives one plus the smallest formula
size as a formal complexity measure. Here size counts binary gates and literals are free. -/
noncomputable def rho {n : ℕ} (f : Table(n + 1)) : ℕ :=
  sInf {k | ∃ F : BooleanFormula (n + 1), gateCost F = some k ∧ ∀ x, F.eval x = f x} + 1

/-- **A minimum-cost formula exists and witnesses the shifted cost.**
Every Boolean truth table of positive width has a literal-leaf formula realizing its minimum.
The canonical measure equals this gate count plus one, and no formula computing the same table
with an admissible gate count uses fewer gates. This includes both constant truth tables.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
web draft of 8 January 2007, §22.1, equation (1), p. 438, takes the smallest size over
representations. Existence in the precise literal-only syntax is verified here. -/
theorem attained {n : ℕ} (f : Table(n + 1)) : ∃ k, (∃ F : BooleanFormula (n + 1),
    gateCost F = some k ∧ ∀ x, F.eval x = f x) ∧ rho f = k+1 ∧
    ∀ j (F : BooleanFormula (n + 1)), gateCost F = some j → (∀ x, F.eval x = f x) → k ≤ j := by
  let S := {k | Has f k}
  have hs : S.Nonempty := total f
  exact ⟨sInf S, Nat.sInf_mem hs, rfl, fun _ F h e => Nat.sInf_le ⟨F,h,e⟩⟩

private theorem rho_le {n k : ℕ} {f : Table(n + 1)} (h : Has f k) : rho f ≤ k+1 :=
  Nat.add_le_add_right (Nat.sInf_le (s := {j | Has f j}) h) 1

/-- **Minimum gate size plus one satisfies the formal-measure inequalities.**
On all truth tables of any fixed positive width, the canonical measure assigns one to each
positive or negative literal. On a pointwise conjunction or disjunction it is at most the sum
of the two component measures. The added one pays for the binary root when two minimizing
trees are joined; no complexity bound is assumed for either component.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
web draft of 8 January 2007, §22.1, equation (1), p. 438 and the preceding literal and gate
conditions, pp. 437–438. This verifies the stated canonical example, not just an upper bound
on an arbitrary formal measure evaluated on a given formula. -/
theorem formal_laws (n : ℕ) :
    (∀ i : Fin (n + 1), rho (fun x => x i) = 1 ∧ rho (fun x => !(x i)) = 1) ∧
    ∀ f g : Table(n + 1), rho (fun x => f x && g x) ≤ rho f + rho g ∧
      rho (fun x => f x || g x) ≤ rho f + rho g := by
  constructor
  · intro i
    have hp := rho_le (lit i).1
    have hn := rho_le (lit i).2
    unfold rho at *
    omega
  · intro f g
    obtain ⟨i,hi,ei,_⟩ := attained f
    obtain ⟨j,hj,ej,_⟩ := attained g
    have ha := rho_le (withAnd hi hj)
    have ho := rho_le (withOr hi hj)
    rw [ei,ej]
    constructor <;> omega

/-- **Exactly the literals attain canonical cost one.**
For a positive-width truth table $f$, the canonical measure is one if and only if $f$ is a
coordinate projection or its complement. In particular a constant function does not count as
a free literal: its representation must contain a binary gate.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
web draft of 8 January 2007, §22.1, equation (1), p. 438, defines the example by shifted
minimum size. Its unit-cost locus under the stated literal-only convention is derived here. -/
theorem rho_eq_one_iff {n : ℕ} (f : Table(n + 1)) : rho f = 1 ↔
    ∃ i : Fin (n + 1), f = (fun x => x i) ∨ f = (fun x => !(x i)) := by
  constructor
  · intro he
    obtain ⟨k,⟨F,hF,hv⟩,hk,_⟩ := attained f
    obtain rfl : k = 0 := by omega
    cases F with
    | input i => exact ⟨i,Or.inl (funext fun x => (hv x).symm)⟩
    | not G => cases G <;> first | contradiction | exact ⟨_,Or.inr (funext fun x => (hv x).symm)⟩
    | const b => contradiction
    | and A B | or A B =>
      cases ha : gateCost A <;> cases hb : gateCost B <;> simp [gateCost,ha,hb] at hF
  · rintro ⟨i,rfl | rfl⟩
    · exact ((formal_laws n).1 i).1
    · exact ((formal_laws n).1 i).2

end Cslib.Complexity.MinimumFormula
