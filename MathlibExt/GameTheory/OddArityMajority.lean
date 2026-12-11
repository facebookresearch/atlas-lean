/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic

/-!
# Individual leaf influences for recursive odd majority

Addresses are words over the child indices, not indices into a flattened ternary cube. The
uniform count is over all assignments to these addresses. At each internal vertex the actual
gate compares the number of positive children to the strict-majority threshold.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 9.2, p. 177, asks for each leaf's influence in a
complete odd-branching majority tree of depth $h$. The general binomial formula is proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.OddArityMajority

open Finset

/-- **Addresses in an odd-branching tree.**
For natural numbers $r$ and $h$, a leaf address is a word of length $h$ over the $2r+1$
possible child indices. The empty word labels the root at depth zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 9.2, p. 177, asks for leaf influences in a complete tree of odd
arity $2r+1$ and depth $h$. The word encoding and the base-case convention are defined here. -/
abbrev Address (r h : ℕ) := Fin h → Fin (2 * r + 1)

private def count {n : ℕ} (u : Fin n → Bool) : ℕ := ∑ i, if u i then 1 else 0

/-- **Recursive majority outcome.**
For natural $r,h$, assign a Boolean sign to each length-$h$ address in the complete tree with
$2r+1$ children per internal node. The output is the root sign obtained by strict majority
at every node; true means positive. Depth zero returns the sole leaf's sign, and branching
one passes its only child's value through.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 9.2, p. 177, asks for the probability of a root change upon a
specified leaf flip in the odd-arity tree. This address-based evaluator is defined here. -/
def outcome (r : ℕ) : (h : ℕ) → (Address r h → Bool) → Bool
  | 0, x => x Fin.elim0
  | h + 1, x => decide (r < ∑ i, if outcome r h (fun w => x (Fin.cons i w)) then 1 else 0)

private def switched {r h : ℕ} (x : Address r h → Bool) (a : Address r h) :=
  Function.update x a (!x a)

-- A flip at a known address changes no other child block.
private def blocks (r h : ℕ) : (Address r (h + 1) → Bool) ≃
    (Fin (2 * r + 1) → Address r h → Bool) where
  toFun x i w := x (Fin.cons i w)
  invFun y a := y (a 0) (Fin.tail a)
  left_inv x := by funext a; simp
  right_inv y := by funext i w; simp

private theorem flipped_block (r h : ℕ) (x : Address r (h + 1) → Bool) (i : Fin (2 * r + 1))
    (w : Address r h) (j : Fin (2 * r + 1)) :
    blocks r h (switched x (Fin.cons i w)) j =
      if j = i then switched (blocks r h x j) w else blocks r h x j := by
  funext z; by_cases hj : j = i <;> by_cases hz : z = w <;>
    simp_all [blocks, switched, Function.update_apply, Fin.cons_inj, eq_comm]

private theorem dual (r h : ℕ) (x : Address r h → Bool) :
    outcome r h (fun w => !x w) = !outcome r h x := by
  induction h with
  | zero => rfl
  | succ h ih =>
    let z (i : Fin (2 * r + 1)) := outcome r h (blocks r h x i)
    have one (v : Bool) : (if !v then (1 : ℕ) else 0) + (if v then 1 else 0) = 1 := by
      cases v <;> rfl
    have hn : count (fun i => !z i) + count z = 2 * r + 1 := by
      unfold count; rw [← sum_add_distrib]
      calc _ = ∑ _i : Fin (2 * r + 1), 1 := by
                apply sum_congr rfl; intro i _; exact one (z i)
           _ = _ := by simp
    change decide (r < count (fun i => outcome r h (fun a => !(blocks r h x i a)))) =
      !decide (r < count z)
    simp only [ih]; change decide (r < count (fun i => !z i)) = !decide (r < count z)
    by_cases hb : r < count z
    · simp [hb, show ¬ r < count (fun i => !z i) by omega]
    · simp [hb, show r < count (fun i => !z i) by omega]

private theorem gate_change (r k : ℕ) (u v : Bool) :
    decide (r < (if u then 1 else 0) + k) ≠ decide (r < (if v then 1 else 0) + k) ↔
      u ≠ v ∧ k = r := by
  cases u <;> cases v <;> simp <;> omega

private theorem along_edge (r h : ℕ) (x : Address r (h + 1) → Bool) (i : Fin (2 * r + 1))
    (a : Address r h) :
    (outcome r (h + 1) (switched x (Fin.cons i a)) ≠ outcome r (h + 1) x) ↔
    outcome r h (switched (blocks r h x i) a) ≠ outcome r h (blocks r h x i) ∧
      count (fun j => outcome r h (blocks r h x (i.succAbove j))) = r := by
  let yes (v : Bool) : ℕ := if v then 1 else 0
  change decide (r < ∑ j, yes (outcome r h (blocks r h (switched x (Fin.cons i a)) j))) ≠
    decide (r < ∑ j, yes (outcome r h (blocks r h x j))) ↔ _
  rw [Fin.sum_univ_succAbove _ i,
    Fin.sum_univ_succAbove (fun j => yes (outcome r h (blocks r h x j))) i]
  simp only [flipped_block, ite_true, Fin.succAbove_ne, ite_false]
  exact gate_change r _ _ _

private noncomputable def prob {X : Type*} (P : X → Prop) : ℚ :=
  (Nat.card {x // P x} : ℚ) / Nat.card X

private theorem transport {X Y : Type*} (e : X ≃ Y) (P : X → Prop)
    (Q : Y → Prop) (h : ∀ x, P x ↔ Q (e x)) : prob P = prob Q := by
  unfold prob; rw [Nat.card_congr (e.subtypeEquiv h), Nat.card_congr e]

private theorem separate {X Y : Type*} (P : X → Prop) (Q : Y → Prop) :
    prob (fun z : X × Y => P z.1 ∧ Q z.2) = prob P * prob Q := by
  classical unfold prob
  rw [Nat.card_congr (Equiv.subtypeProdEquivProd (p := P) (q := Q)), Nat.card_prod,
    Nat.card_prod]; push_cast; apply mul_div_mul_comm

-- A self-dual Boolean output factors uniform inputs into a fair sign and a residual label.
private def factor {X : Type*} (g : X → Bool) (c : X → X) (hc : Function.Involutive c)
    (hg : ∀ x, g (c x) = !g x) : X ≃ Bool × {x // g x = false} where
  toFun x := (g x, if h : g x = true then ⟨c x, by simp [hg, h]⟩ else ⟨x, by simpa using h⟩)
  invFun z := if z.1 then c z.2.val else z.2.val
  left_inv x := by cases hx : g x <;> simp [hx, hc x]
  right_inv := by rintro ⟨b, x, hx⟩; cases b <;> simp [hx, hg, hc x]

private theorem true_prob (X : Type*) [Finite X] [Nonempty X] : prob (fun _ : X => True) = 1 := by
  classical
  let _ := Fintype.ofFinite X
  simp [prob, Nat.card_eq_fintype_card, Fintype.card_ne_zero]

private def support (m : ℕ) : (Fin m → Bool) ≃ Finset (Fin m) where
  toFun z := univ.filter fun j => z j
  invFun s j := decide (j ∈ s)
  left_inv z := by funext i; simp
  right_inv s := by ext i; simp

private theorem tie (r : ℕ) : prob (fun z : Fin (2 * r) → Bool => count z = r) =
    (((2 * r).choose r : ℕ) : ℚ) / 2 ^ (2 * r) := by
  have e (z : Fin (2 * r) → Bool) : count z = (support _ z).card := by simp [count, support]
  rw [transport (support _) _ (fun s => s.card = r) (fun z => by rw [e])]
  simp [prob, Nat.card_eq_fintype_card, Fintype.card_finset_len, Fintype.card_finset]

private theorem peer_tie (r h : ℕ) :
    prob (fun z : Fin (2 * r) → Address r h → Bool => count (fun j => outcome r h (z j)) = r) =
      (((2 * r).choose r : ℕ) : ℚ) / 2 ^ (2 * r) := by
  classical
  let X := Address r h → Bool
  let g := outcome r h
  let c (x : X) := fun a => !x a
  let F := {x : X // g x = false}
  let e := factor g c (fun _ => by funext; simp [c]) (dual r h)
  have : Nonempty F := ⟨(e (fun _ => false)).2⟩
  let m := 2 * r
  let pack : (Fin m → X) ≃ (Fin m → Bool) × (Fin m → F) :=
    (Equiv.piCongrRight (fun _ => e)).trans (Equiv.arrowProdEquivProdArrow _ _ _)
  have coord (x : Fin m → X) : (pack x).1 = fun j => outcome r h (x j) := by
    simp [pack, e, factor, g]
  rw [← tie r, transport pack (fun z => count (fun j => outcome r h (z j)) = r)
    (fun p => count p.1 = r ∧ True) (fun x => by rw [coord]; simp)]
  rw [separate (fun z : Fin m → Bool => count z = r) (fun _ : Fin m → F => True),
    true_prob, mul_one]

/-- **Influence of any leaf in recursive odd majority.**
Let $r,h$ be natural numbers. Give all leaves of the complete $(2r+1)$-ary tree of depth $h$
independent fair Boolean signs. Every internal sign is the strict majority of its children.
For each fixed leaf, the probability that negating just its sign changes the root equals
$\bigl(\binom{2r}{r}/2^{2r}\bigr)^h$. The probability is the fraction of all full sign assignments
that change the outcome. The result includes a unary tree and depth zero, in both cases giving
influence one. It is not an expected number of turns.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 9.2, p. 177, asks for the influence of a specified
leaf of a complete $b$-ary majority tree with $b=2r+1$. The binomial formula, its range and its
base cases are proved here. -/
theorem leaf_influence (r h : ℕ) (a : Address r h) :
    (Fintype.card {x : Address r h → Bool //
      outcome r h (Function.update x a (!x a)) ≠ outcome r h x} : ℚ) /
      Fintype.card (Address r h → Bool) =
      ((((2 * r).choose r : ℕ) : ℚ) / 2 ^ (2 * r)) ^ h := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  change prob (fun x : Address r h → Bool => outcome r h (switched x a) ≠ outcome r h x) = _
  induction h with
  | zero =>
    have ha : a = Fin.elim0 := Subsingleton.elim ..
    rw [show (fun x : Address r 0 → Bool => outcome r 0 (switched x a) ≠ outcome r 0 x) =
      (fun _ => True) by funext x; simp [ha, outcome, switched]]
    simp [true_prob]
  | succ h ih =>
    let i := a 0
    let w := Fin.tail a
    have ha : Fin.cons i w = a := Fin.cons_self_tail a
    let X := Address r h → Bool
    let peel : (Address r (h + 1) → Bool) ≃ X × (Fin (2 * r) → X) :=
      (blocks r h).trans (Fin.insertNthEquiv (fun _ => X) i).symm
    let P (x : X) := outcome r h (switched x w) ≠ outcome r h x
    let Q (x : Fin (2 * r) → X) := count (fun j => outcome r h (x j)) = r
    have edge (x : Address r (h + 1) → Bool) :
        (outcome r (h + 1) (switched x a) ≠ outcome r (h + 1) x) ↔ P (peel x).1 ∧ Q (peel x).2 := by
      simpa only [P, Q, peel, Equiv.trans_apply, Fin.insertNthEquiv_symm_apply,
        Fin.removeNth_apply, ha] using along_edge r h x i w
    rw [transport peel _ (fun z => P z.1 ∧ Q z.2) edge, separate P Q]
    change prob (fun x => outcome r h (switched x w) ≠ outcome r h x) *
      prob (fun x : Fin (2 * r) → X => count (fun j => outcome r h (x j)) = r) = _
    rw [ih w, peer_tie]
    ring

end MathlibExt.GameTheory.OddArityMajority
