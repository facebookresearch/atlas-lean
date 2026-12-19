/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.FewestSettlementTransfers.Partition
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Tauto

/-!
# Executing a partition as a settlement script

A negative balance owes money and a positive balance is owed money. Within each zero-sum
block, pay the smaller of the current debt and credit, retiring at least one endpoint at
each step. The global optimization chooses the blocks; arbitrary greedy choices within a
single *optimal* block then suffice.
-/

public section

namespace Cslib.Algorithms.Lean.FewestSettlementTransfers

open Finset

variable {V : Type*} [DecidableEq V]

/-- **One payment between labeled accounts.** The payer transfers the indicated natural
number of units to the payee. The legality condition separately requires a strictly
positive amount and sufficient outstanding debt and credit.

Source: Pătcaş, [§1, Definitions 2, 4 and 5, pp. 193–194](https://arxiv.org/pdf/1111.3663v1#page=3), for directed
transfers and integer net balances. -/
structure Payment (V : Type*) where
  /-- Account making the transfer. -/
  payer : V
  /-- Account receiving the transfer. -/
  payee : V
  /-- Number of units paid. -/
  amount : ℕ
  deriving DecidableEq, Repr

/-- **Remaining balances after payment.** Outstanding debt is negative and credit is
positive. Add the amount to the payer’s balance and subtract it from the payee’s. A
self-payment therefore leaves every balance unchanged. The update does not check legality.

Source: Pătcaş, [§1, Definitions 4–5](https://arxiv.org/pdf/1111.3663v1#page=3), for the net-balance
condition; the signs here use the outstanding-credit convention. -/
@[expose] def Payment.post (t : Payment V) (b : V → ℤ) (x : V) : ℤ :=
  b x + (if x = t.payer then (t.amount : ℤ) else 0) - (if x = t.payee then (t.amount : ℤ) else 0)

/-- **A payment uses only outstanding debt and credit.** Its amount is positive, never
exceeds the payer's remaining debt or the payee's remaining claim, and no self-payment
is allowed.

Source: Pătcaş, [§3.3, p. 197](https://arxiv.org/pdf/1111.3663v1#page=6), for clearing a
block with at most one fewer transactions than participants. These bounds are explicit here. -/
@[expose] def Payment.Allowed (t : Payment V) (b : V → ℤ) : Prop :=
  t.payer ≠ t.payee ∧ 0 < t.amount ∧ (t.amount : ℤ) ≤ -b t.payer ∧ (t.amount : ℤ) ≤ b t.payee

/-- **Execute the transfer list in order.** Balances for each payment include all the
payments before it. The empty script changes nothing.

Source: Pătcaş, [§1, Definitions 4–5](https://arxiv.org/pdf/1111.3663v1#page=3), for the settlement
objective; the sequential execution is defined here. -/
@[expose] def run (b : V → ℤ) : List (Payment V) → V → ℤ
  | [] => b
  | t :: rest => run (t.post b) rest

/-- **Every payment is legal at the time it is made.** Each transfer must be allowed
for the balances left by the earlier transfers. Legality alone need not clear the input
(the empty script is always legal), and clearing the input need not imply legality.

Source: the transaction construction for zero-sum blocks in Pătcaş,
[§3.3](https://arxiv.org/pdf/1111.3663v1#page=6); the sequential condition is given here. -/
@[expose] def Legal (b : V → ℤ) : List (Payment V) → Prop
  | [] => True
  | t :: rest => t.Allowed b ∧ Legal (t.post b) rest

private theorem run_append (b : V → ℤ) (p q : List (Payment V)) :
    run b (p ++ q) = run (run b p) q := by
  induction p generalizing b with | nil => rfl | cons t l ih => exact ih (t.post b)

private theorem legal_append {b : V → ℤ} {p q : List (Payment V)} (hp : Legal b p)
    (hq : Legal (run b p) q) : Legal b (p ++ q) := by
  induction p generalizing b with | nil => exact hq | cons t l ih => exact ⟨hp.1,ih hp.2 hq⟩

/-- **No change in a closed group's net balance.** If either both endpoints or neither
endpoint belong to a group, a payment leaves its total unchanged. This conclusion
does not require legality of the payment.

Source: Pătcaş, [§1, Definition 5, p. 194](https://arxiv.org/pdf/1111.3663v1#page=3), for net balance in
the transaction graph. The group-sum identity is proved here. -/
theorem Payment.sum_post (t : Payment V) (b : V → ℤ) (S : Finset V)
    (closed : t.payer ∈ S ↔ t.payee ∈ S) : ∑ x ∈ S, t.post b x = ∑ x ∈ S, b x := by
  simp only [Payment.post,sum_sub_distrib,sum_add_distrib,sum_ite_eq',closed,add_sub_cancel_right]

private def offer [LinearOrder V] (b : V → ℤ) (S : Finset V) : Option (Payment V) :=
  let neg := S.filter fun x => b x < 0
  let pos := S.filter fun x => 0 < b x
  if hn : neg.Nonempty then if hp : pos.Nonempty then
    let x := neg.min' hn; let y := pos.min' hp
    some ⟨x,y,(min (-b x) (b y)).toNat⟩
  else none else none

private theorem offer_spec [LinearOrder V] (b : V → ℤ) (S : Finset V) (zero : ∑ x ∈ S, b x = 0) :
    match offer b S with
    | none => ∀ x ∈ S, b x = 0
    | some t => t.payer ∈ S ∧ t.payee ∈ S ∧ t.Allowed b ∧
        (t.post b t.payer = 0 ∨ t.post b t.payee = 0) := by
  unfold offer; dsimp only
  by_cases hn : (S.filter fun x => b x < 0).Nonempty
  · rw [dite_eq_left hn]; by_cases hp : (S.filter fun x => 0 < b x).Nonempty
    · rw [dite_eq_left hp]
      let x := (S.filter fun x => b x < 0).min' hn; let y := (S.filter fun x => 0 < b x).min' hp
      have a := mem_filter.mp (min'_mem _ hn); have c := mem_filter.mp (min'_mem _ hp)
      change x ∈ S ∧ b x < 0 at a; change y ∈ S ∧ 0 < b y at c
      have ne : x ≠ y := fun e => (e ▸ a.2).not_gt c.2
      let m := min (-b x) (b y)
      change x ∈ S ∧ y ∈ S ∧ (Payment.mk x y m.toNat).Allowed b ∧ _
      have pos : 0 < m := lt_min (by omega) c.2
      have exactAmount : (m.toNat : ℤ) = m := Int.toNat_of_nonneg pos.le
      refine ⟨a.1,c.1,⟨ne,show 0 < m.toNat by omega,by rw [exactAmount]; exact min_le_left ..,
        by rw [exactAmount]; exact min_le_right ..⟩,?_⟩
      change (Payment.mk x y m.toNat).post b x = 0 ∨ (Payment.mk x y m.toNat).post b y = 0
      simp [Payment.post,ne,Ne.symm ne,exactAmount,m]; omega
    · rw [dite_eq_right hp]; apply (sum_eq_zero_iff_of_nonpos _).mp zero
      intro x hx; by_contra! pos; exact hp ⟨x,mem_filter.mpr ⟨hx,pos⟩⟩
  · rw [dite_eq_right hn]; apply (sum_eq_zero_iff_of_nonneg _).mp zero
    intro x hx; by_contra! neg; exact hn ⟨x,mem_filter.mpr ⟨hx,neg⟩⟩

private def clear [LinearOrder V] : ℕ → (V → ℤ) → Finset V → List (Payment V)
  | 0,_,_ => []
  | k+1,b,S => match offer b S with
    | none => []
    | some t => let c := t.post b
                t :: clear k c (S.erase (if c t.payer = 0 then t.payer else t.payee))

private theorem clear_spec [LinearOrder V] (k : ℕ) (b : V → ℤ) (S : Finset V)
    (room : S.card ≤ k) (zero : ∑ x ∈ S, b x = 0) :
    let p := clear k b S
    Legal b p ∧ (∀ x ∈ S, run b p x = 0) ∧ (∀ x ∉ S, run b p x = b x) ∧ p.length ≤ S.card - 1 := by
  induction k generalizing b S with
  | zero => have emp := card_eq_zero.mp (by omega : S.card = 0); subst S; simp [clear,Legal,run]
  | succ k ih =>
    have h := offer_spec b S zero; rw [clear]; cases eq : offer b S with
    | none => rw [eq] at h; exact ⟨trivial,h,fun _ _ => rfl,Nat.zero_le _⟩
    | some t =>
      rw [eq] at h; obtain ⟨early,late,ok,either⟩ := h
      let v := if t.post b t.payer = 0 then t.payer else t.payee
      have vin : v ∈ S := by dsimp [v]; split <;> assumption
      have gone : t.post b v = 0 := by dsimp [v]; split <;> tauto
      have sum := t.sum_post b S (iff_of_true early late)
      have remSum := sum_erase_add (f := t.post b) S vin
      have sz := card_erase_of_mem vin
      obtain ⟨safe,inside,outside,len⟩ := ih (t.post b) (S.erase v) (by omega) (by omega)
      refine ⟨⟨ok,safe⟩,?_,?_,?_⟩
      · intro x hx; by_cases e : x = v
        · subst x; exact (outside v (by simp)).trans gone
        · exact inside _ (mem_erase.mpr ⟨e,hx⟩)
      · intro x hx; have ne₁ : x ≠ t.payer := fun e => hx (e ▸ early)
        have ne₂ : x ≠ t.payee := fun e => hx (e ▸ late)
        exact (outside x (by simp [hx])).trans (by simp [Payment.post,ne₁,ne₂])
      · have distinct : t.payer ≠ t.payee := ok.1
        have two := card_le_card (show ({t.payer,t.payee} : Finset V) ⊆ S from
          insert_subset early (singleton_subset_iff.mpr late))
        rw [card_pair distinct] at two
        change (clear k (t.post b) (S.erase v)).length + 1 ≤ S.card - 1; omega

/-- **Execute a supplied list of account blocks.** In each block, repeatedly pay the
smaller outstanding magnitude between the first debtor and first creditor in account order.
Use the resulting balances for the next block. This operation does not validate the block
list: clearing the specified accounts is guaranteed for a balanced partition, not for
an arbitrary list. A nonzero-total block may retain an unpaid balance.

Source: Pătcaş, [§3.3, p. 197](https://arxiv.org/pdf/1111.3663v1#page=6), for settlement
within each block. The executable sign-preserving payment choices are given here. -/
def discharge [LinearOrder V] (b : V → ℤ) : List (Finset V) → List (Payment V)
  | [] => []
  | A :: rest => let p := clear A.card b A
                 p ++ discharge (run b p) rest

/-- **Settlement upper bound with actual payments.** For a balanced partition of an
account set, the resulting legal script clears every balance in that set, leaves the
other accounts unchanged, and uses at most the number of accounts minus the block count.

Source: Pătcaş, [§3.3, p. 197](https://arxiv.org/pdf/1111.3663v1#page=6), for the bound
per zero-sum block. The sequential legality and preservation claims are proved here. -/
theorem discharge_spec [LinearOrder V] (b : V → ℤ) (S : Finset V) (parts : List (Finset V))
    (valid : Balanced b S parts) :
    let p := discharge b parts
    Legal b p ∧ (∀ x ∈ S, run b p x = 0) ∧ (∀ x ∉ S, run b p x = b x) ∧
      p.length + parts.length ≤ S.card := by
  induction parts generalizing S b with
  | nil => change S = ∅ at valid; subst S; simp [discharge,Legal,run]
  | cons A rest ih =>
    obtain ⟨ne,sub,z,tail⟩ := valid; let p := clear A.card b A; let c := run b p
    obtain ⟨legal,inside,outside,len⟩ := clear_spec A.card b A le_rfl z
    have agree (x) (hx : x ∈ S \ A) : b x = c x := (outside x (mem_sdiff.mp hx).2).symm
    obtain ⟨other,yes,no,le⟩ := ih c (S \ A) (tail.congr agree)
    change Legal b (p ++ discharge c rest) ∧ _; refine ⟨legal_append legal other,?_,?_,?_⟩
    · intro x hx; rw [discharge,run_append]; by_cases ax : x ∈ A
      · exact (no x (by simp [ax])).trans (inside x ax)
      · exact yes x (mem_sdiff.mpr ⟨hx,ax⟩)
    · intro x hx; rw [discharge,run_append]; exact (no x (by simp [hx])).trans
        (outside x (fun ax => hx (sub ax)))
    · change (p ++ discharge c rest).length + (A::rest).length ≤ _
      rw [List.length_append,List.length_cons,card_sdiff_of_subset sub] at *
      have := card_pos.mpr ne; have := card_le_card sub; change p.length ≤ A.card - 1 at len; omega

end Cslib.Algorithms.Lean.FewestSettlementTransfers
