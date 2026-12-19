/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

/-!
# Minimum capacity-feasible prefix directory

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary storage at finite hash addresses, pp. 66–67. Vadhan seeks a fixed table free of
static key collisions. The binary directory, local capacity constraint and optimal pruning are
derived for supplied full-address loads.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.CapacityPrunedHashDirectory

/-- **Full-address load tree.** A terminal stores the number of keys with exactly
that full address. An internal branch separates the two possibilities for the next hash
bit. Zero counts are legitimate, and prefixes without keys still have an address range.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary storage at finite hash addresses, pp. 66–67. Vadhan describes finite hash
addresses. The binary address tree here retains full-address multiplicities, which may exceed
one. -/
inductive Loads where
  | full (n : ℕ)
  | fork (left right : Loads)
  deriving DecidableEq

/-- **Subtree key count.**
Add full-address loads below this prefix, counting distinct stored keys even at one address.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary storage at finite hash addresses, pp. 66–67. This quantity describes the
prefix-storage model derived here from the static dictionary setup. -/
def total : Loads → ℕ
  | .full n => n
  | .fork l r => total l+total r

/-- **Physical directory layout.** A stop represents one stored bucket; a split
retains both child layouts. A layout is valid only if it follows the full address tree and
every stopped prefix has load at most the prescribed capacity. Empty siblings are counted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary storage at finite hash addresses, pp. 66–67. The source uses static table
slots. This layout model uses separately stored prefix buckets and does not count replicated
pointers in a flat directory. -/
inductive Layout where
  | stop
  | split (left right : Layout)
  deriving DecidableEq

/-- **Number of physical buckets.**
A stopped prefix costs one bucket, even if it covers only empty addresses.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary storage at finite hash addresses, pp. 66–67. This quantity describes the
prefix-storage model derived here from the static dictionary setup. -/
def leaves : Layout → ℕ
  | .stop => 1
  | .split l r => leaves l+leaves r

/-- **Capacity-feasible layout.**
A stop must fit its entire prefix load. Splits are allowed only at internal address nodes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary storage at finite hash addresses, pp. 66–67. This quantity describes the
prefix-storage model derived here from the static dictionary setup. -/
def valid (B : ℕ) : Loads → Layout → Prop
  | x,.stop => total x ≤ B
  | .full _,.split _ _ => False
  | .fork l r,.split a b => valid B l a ∧ valid B r b

/-- **Terminal feasibility.**
At each complete address the load must fit: no further prefix split is available there.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary storage at finite hash addresses, pp. 66–67. This quantity describes the
prefix-storage model derived here from the static dictionary setup. -/
def fits (B : ℕ) : Loads → Prop
  | .full n => n ≤ B
  | .fork l r => fits B l ∧ fits B r

/-- **Overloaded internal prefixes.**
Count every internal prefix whose total load exceeds the supplied capacity; a terminal is
never counted as a split.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary storage at finite hash addresses, pp. 66–67. This quantity describes the
prefix-storage model derived here from the static dictionary setup. -/
def forced (B : ℕ) : Loads → ℕ
  | .full _ => 0
  | .fork l r => (if B<total l+total r then 1 else 0)+forced B l+forced B r

/-- **The capacity cutoff layout.** Stop as soon as the current prefix fits. At an
overfull full address the output is just a placeholder stop, and no valid layout then exists.
The cutoff requires no assumptions on the order of earlier insertions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary storage at finite hash addresses, pp. 66–67. Vadhan asks that collisions not
spoil the stored keys. Here a positive bucket capacity is not required, and feasibility depends
on the worst terminal count. -/
def prune (B : ℕ) : Loads → Layout
  | .full _ => .stop
  | .fork l r => if total l+total r ≤ B then .stop else .split (prune B l) (prune B r)

/-- **The unique smallest valid directory has one more bucket than forced splits.**
For a finite binary load tree, a capacity-feasible layout exists iff every terminal load
fits. When feasible, pruning at the first fitting prefix gives the unique layout with the
least leaf count. Its count is one plus the number of overloaded internal prefixes. The
formula charges empty leaves and does not treat capacity overflow at a terminal as fixable.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary storage at finite hash addresses, pp. 66–67. Vadhan analyzes a fixed hash
table. These feasibility, minimality and physical storage formulas refer to a recursively
splittable directory instead. -/
theorem optimal (B : ℕ) (x : Loads) :
    ((∃ p,valid B x p) ↔ fits B x) ∧ (valid B x (prune B x) ↔ fits B x) ∧
      leaves (prune B x)=1+forced B x ∧
      ∀ p,valid B x p → leaves (prune B x) ≤ leaves p ∧
        (leaves (prune B x)=leaves p ↔ p=prune B x) := by
  have positive (p : Layout) : 0<leaves p := by induction p <;> simp_all [leaves]
  have light (x : Loads) (h : total x ≤ B) : fits B x ∧ forced B x=0 := by
    induction x with
    | full n => exact ⟨h,rfl⟩
    | fork l r il ir =>
      change total l+total r ≤ B at h; obtain ⟨a,b⟩ := il (by omega); obtain ⟨c,d⟩ := ir (by omega)
      exact ⟨⟨a,c⟩,by simp [forced,b,d,not_lt.mpr h]⟩
  induction x with
  | full n =>
    refine ⟨⟨?_,fun h ↦ ⟨.stop,h⟩⟩,Iff.rfl,rfl,?_⟩
    · rintro ⟨p,h⟩; cases p <;> simp_all [valid,fits,total]
    · intro p h; cases p <;> simp_all [valid,prune,leaves]
  | fork l r il ir =>
    have sound (p : Layout) (h : valid B (.fork l r) p) : fits B (.fork l r) := by
      cases p with
      | stop => exact (light _ h).1
      | split a b => exact ⟨il.1.mp ⟨a,h.1⟩,ir.1.mp ⟨b,h.2⟩⟩
    by_cases h : total l+total r ≤ B
    · have pair := light (.fork l r) h; simp only [prune,ite_eq_left h,leaves,pair.2,Nat.add_zero]
      refine ⟨⟨fun _ ↦ pair.1,fun _ ↦ ⟨.stop,h⟩⟩,⟨fun _ ↦ pair.1,fun _ ↦ h⟩,True.intro,?_⟩
      intro p _; cases p with
      | stop => simp [leaves]
      | split a b => simp [leaves]; have := positive a; have := positive b; omega
    · have cut : prune B (.fork l r)=.split (prune B l) (prune B r) := by simp [prune,h]
      have ok : valid B (.fork l r) (prune B (.fork l r)) ↔ fits B (.fork l r) := by
        rw [cut]; change (_ ∧ _) ↔ (_ ∧ _); exact and_congr il.2.1 ir.2.1
      refine ⟨⟨fun ⟨p,v⟩ ↦ sound p v,fun f ↦ ⟨_,ok.mpr f⟩⟩,ok,?_,?_⟩
      · simp only [cut,leaves,forced,ite_eq_left (lt_of_not_ge h),il.2.2.1,ir.2.2.1]; omega
      · intro p hp; cases p with
        | stop => exact (h hp).elim
        | split a b =>
          obtain ⟨la,ea⟩ := il.2.2.2 a hp.1; obtain ⟨lb,eb⟩ := ir.2.2.2 b hp.2
          rw [cut]; simp only [leaves,Layout.split.injEq]; refine ⟨Nat.add_le_add la lb,⟨?_,?_⟩⟩
          · intro sz; exact ⟨ea.mp (by omega),eb.mp (by omega)⟩
          · rintro ⟨rfl,rfl⟩; rfl

end MathlibExt.Combinatorics.CapacityPrunedHashDirectory
