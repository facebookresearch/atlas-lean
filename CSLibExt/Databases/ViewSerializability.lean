/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.Serializability

/-!
# View serializability

Schedules are lists of read and write operations `Op n X`, as in
`CSLibExt.Databases.Serializability`; there are no commit or abort operations.

* `ReadsFrom s w r`: in `s`, the read `r` reads its item from the write `w`: `w` comes before `r`,
  and every other write of the item comes before `w` or after `r`.
* `ReadsInitial s r`: the read `r` reads the initial value of its item: every write of the item
  comes after `r`.
* `FinalWrite s w`: the write `w` is the last write of its item.
* `ViewEquiv s s'`: `s'` is a permutation of `s` with the same reads-from pairs, the same initial
  reads and the same final writes. `ViewSerializable s`: `s` is view-equivalent to a serial
  schedule.
* `ConflictEquiv.viewEquiv` and `ConflictSerializable.viewSerializable`: conflict equivalence
  implies view equivalence, so every conflict-serializable schedule is view-serializable.

## References

* P. A. Bernstein, V. Hadzilacos and N. Goodman, *Concurrency Control and Recovery in Database
  Systems*, Addison-Wesley, 1987, Chapter 2.
* C. H. Papadimitriou, *The serializability of concurrent database updates*, Journal of the ACM
  26(4), 1979, 631–653.
-/

@[expose] public section

namespace Cslib.Databases

open scoped List

variable {n : ℕ} {X : Type*}

/-- Two operations on the same data item, at least one of which is a write, belong to the same
transaction or conflict, so their relative order matters. -/
theorem Op.orderMatters_of_item_eq {a b : Op n X} (hi : a.item = b.item)
    (hw : a.access = .write ∨ b.access = .write) : a.OrderMatters b := by
  by_cases ht : a.txn = b.txn
  · exact Or.inl ht
  · exact Or.inr ⟨ht, hi, hw⟩

/-- **Reads-from.** In a schedule $s$, a read $r$ reads its data item from a write $w$ when $w$
writes the item that $r$ reads, $w$ occurs before $r$, and every other write of the item in $s$
occurs before $w$ or after $r$. -/
def ReadsFrom (s : List (Op n X)) (w r : Op n X) : Prop :=
  w.access = .write ∧ r.access = .read ∧ w.item = r.item ∧ [w, r] <+ s ∧
    ∀ w' ∈ s, w'.access = .write → w'.item = r.item → w' ≠ w → [w', w] <+ s ∨ [r, w'] <+ s

instance [DecidableEq X] (s : List (Op n X)) (w r : Op n X) : Decidable (ReadsFrom s w r) := by
  unfold ReadsFrom
  infer_instance

/-- **Initial read.** In a schedule $s$, a read $r$ of $s$ reads the initial value of its data
item when every write of the item in $s$ occurs after $r$. -/
def ReadsInitial (s : List (Op n X)) (r : Op n X) : Prop :=
  r ∈ s ∧ r.access = .read ∧ ∀ w ∈ s, w.access = .write → w.item = r.item → [r, w] <+ s

instance [DecidableEq X] (s : List (Op n X)) (r : Op n X) : Decidable (ReadsInitial s r) := by
  unfold ReadsInitial
  infer_instance

/-- **Final write.** In a schedule $s$, a write $w$ of $s$ is the final write of its data item
when every other write of the item in $s$ occurs before $w$. -/
def FinalWrite (s : List (Op n X)) (w : Op n X) : Prop :=
  w ∈ s ∧ w.access = .write ∧ ∀ w' ∈ s, w'.access = .write → w'.item = w.item → w' ≠ w →
    [w', w] <+ s

instance [DecidableEq X] (s : List (Op n X)) (w : Op n X) : Decidable (FinalWrite s w) := by
  unfold FinalWrite
  infer_instance

/-- **View equivalence.** A schedule $s'$ is view-equivalent to a schedule $s$ when $s'$ is a
permutation of $s$ and the two schedules have the same reads-from pairs, the same initial reads
and the same final writes. The operations are quantified over $s$; each relation only holds for
operations of the schedule, and $s'$ has the same operations. It does not require each
transaction's operations to keep their order. -/
def ViewEquiv (s s' : List (Op n X)) : Prop :=
  s.Perm s' ∧ (∀ w ∈ s, ∀ r ∈ s, ReadsFrom s w r ↔ ReadsFrom s' w r) ∧
    (∀ r ∈ s, ReadsInitial s r ↔ ReadsInitial s' r) ∧ ∀ w ∈ s, FinalWrite s w ↔ FinalWrite s' w

instance [DecidableEq X] (s s' : List (Op n X)) : Decidable (ViewEquiv s s') := by
  unfold ViewEquiv
  infer_instance

/-- **View-serializable schedule.** A schedule $s$ is view-serializable when some serial schedule
is view-equivalent to $s$. -/
def ViewSerializable (s : List (Op n X)) : Prop := ∃ s', IsSerial s' ∧ ViewEquiv s s'

private theorem readsFrom_of {s s' : List (Op n X)} (hmem : ∀ a, a ∈ s' → a ∈ s)
    (ho : ∀ a b, a.OrderMatters b → [a, b] <+ s → [a, b] <+ s') {w r : Op n X}
    (h : ReadsFrom s w r) : ReadsFrom s' w r := by
  obtain ⟨hw, hr, hi, hwr, hno⟩ := h
  refine ⟨hw, hr, hi, ho w r (Op.orderMatters_of_item_eq hi (Or.inl hw)) hwr, ?_⟩
  intro w' hw' hw'w hw'i hne
  rcases hno w' (hmem w' hw') hw'w hw'i hne with h₁ | h₁
  · exact Or.inl (ho w' w (Op.orderMatters_of_item_eq (hw'i.trans hi.symm) (Or.inl hw'w)) h₁)
  · exact Or.inr (ho r w' (Op.orderMatters_of_item_eq hw'i.symm (Or.inr hw'w)) h₁)

private theorem readsInitial_of {s s' : List (Op n X)} (hmem : ∀ a, a ∈ s → a ∈ s')
    (hmem' : ∀ a, a ∈ s' → a ∈ s) (ho : ∀ a b, a.OrderMatters b → [a, b] <+ s → [a, b] <+ s')
    {r : Op n X} (h : ReadsInitial s r) : ReadsInitial s' r := by
  obtain ⟨hrs, hr, hall⟩ := h
  refine ⟨hmem r hrs, hr, fun w hw hww hwi => ?_⟩
  exact ho r w (Op.orderMatters_of_item_eq hwi.symm (Or.inr hww)) (hall w (hmem' w hw) hww hwi)

private theorem finalWrite_of {s s' : List (Op n X)} (hmem : ∀ a, a ∈ s → a ∈ s')
    (hmem' : ∀ a, a ∈ s' → a ∈ s) (ho : ∀ a b, a.OrderMatters b → [a, b] <+ s → [a, b] <+ s')
    {w : Op n X} (h : FinalWrite s w) : FinalWrite s' w := by
  obtain ⟨hws, hw, hall⟩ := h
  refine ⟨hmem w hws, hw, fun w' hw' hw'w hw'i hne => ?_⟩
  exact ho w' w (Op.orderMatters_of_item_eq hw'i (Or.inl hw'w))
    (hall w' (hmem' w' hw') hw'w hw'i hne)

/-- **Conflict-equivalent schedules are view-equivalent.** If a schedule $s'$ is
conflict-equivalent to a schedule $s$, then $s'$ is view-equivalent to $s$. Compare Bernstein,
Hadzilacos and Goodman, *Concurrency Control and Recovery in Database Systems*, proof of
Theorem 2.4, pp. 40–41, where it is shown for a committed projection and a serial history;
this general commit-free version is derived here. -/
theorem ConflictEquiv.viewEquiv {s s' : List (Op n X)} (h : ConflictEquiv s s') :
    ViewEquiv s s' := by
  obtain ⟨hp, ho⟩ := h
  have h₁ : ∀ a, a ∈ s → a ∈ s' := fun _ => hp.mem_iff.1
  have h₂ : ∀ a, a ∈ s' → a ∈ s := fun _ => hp.mem_iff.2
  have o₁ : ∀ a b, a.OrderMatters b → [a, b] <+ s → [a, b] <+ s' :=
    fun a b hab => (ho a b hab).1
  have o₂ : ∀ a b, a.OrderMatters b → [a, b] <+ s' → [a, b] <+ s :=
    fun a b hab => (ho a b hab).2
  exact ⟨hp, fun _ _ _ _ => ⟨readsFrom_of h₂ o₁, readsFrom_of h₁ o₂⟩,
    fun _ _ => ⟨readsInitial_of h₁ h₂ o₁, readsInitial_of h₂ h₁ o₂⟩,
    fun _ _ => ⟨finalWrite_of h₁ h₂ o₁, finalWrite_of h₂ h₁ o₂⟩⟩

/-- **Conflict-serializable schedules are view-serializable.** Every conflict-serializable
schedule is view-serializable. Compare Bernstein, Hadzilacos and Goodman, *Concurrency Control
and Recovery in Database Systems*, Theorem 2.4, p. 40, stated there for the
committed projections of prefixes of a history; this commit-free version is derived here. -/
theorem ConflictSerializable.viewSerializable {s : List (Op n X)} (h : ConflictSerializable s) :
    ViewSerializable s := by
  obtain ⟨s', hs', he⟩ := h
  exact ⟨s', hs', he.viewEquiv⟩

end Cslib.Databases
