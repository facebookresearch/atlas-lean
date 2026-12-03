/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.TwoPhaseLocking

/-!
# Conflict serializability by adjacent swaps, on occurrence histories

Connects the swap formulation of conflict serializability to the order-based definitions of
`CSLibExt.Databases.Serializability` and `CSLibExt.Databases.TwoPhaseLocking`, used unchanged.
There are no commit or abort actions.

* `conflictEquiv_iff_reflTransGen_adjSwap`: without repeated operations, conflict equivalence
  is reachability by adjacent swaps (`AdjSwap`).
* Histories are lists of `RawOp n X` and may repeat values. `label` numbers each transaction's
  operations by occurrence; it has no repetition, erasure inverts it, and it transfers swaps,
  seriality and precedence edges. `relabel` does the same for the reads and writes of a locked
  schedule, keeping lock actions, positions and the lock predicates.
* `swapSerializable_iff_conflictSerializable_label`, `swapSerializable_iff_isAcyclic`, a serial
  witness from a topological order, and both two-phase locking theorems for erased histories.
  They take lock coverage (`LocksCover`) as a premise; for a well-formed schedule it is the
  first component of `WellFormed`.

On raw `[a, b, a, b]` (writes of one item by two transactions) native `IsSerial` and
`ConflictSerializable` hold, yet the occurrence history is not swap-serializable.

Without the no-repetition hypothesis of `conflictEquiv_iff_reflTransGen_adjSwap` the two notions
differ: the tests check that `[a, b, a, b]` and `[b, a, b, a]`, for reads of two different items
by one transaction, are conflict-equivalent, yet the second is not reachable from the first by
swaps.

## References

* A. Silberschatz, H. F. Korth and S. Sudarshan, *Database System Concepts*, 7th edition,
  McGraw-Hill, 2019, §17.6 (Serializability); companion slides for Chapter 17, slides 17.11 and
  17.17–17.19 (schedules, conflicting instructions, swaps, conflict equivalence and
  serializability), and for Chapter 18, slides 18.3–18.4 and 18.9–18.10 (locks and two-phase
  locking).
* P. A. Bernstein, V. Hadzilacos and N. Goodman, *Concurrency Control and Recovery in Database
  Systems*, Addison-Wesley, 1987, Chapter 3 (two-phase locking and the 2PL theorem).
* K. P. Eswaran, J. N. Gray, R. A. Lorie and I. L. Traiger, *The notions of consistency and
  predicate locks in a database system*, Communications of the ACM 19(11), 1976.
-/

@[expose] public section

namespace Cslib.Databases

open Cslib.Algorithms.Lean

/-! ### Adjacent swaps -/

/-- **Adjacent swap step.** `SwapStep r l l'`: the list `l'` is `l` with two adjacent entries
`a, b` (in this order in `l`) exchanged, where `r a b` holds. -/
inductive SwapStep {α : Type*} (r : α → α → Prop) : List α → List α → Prop
  /-- Exchange the adjacent entries `a, b` of `l ++ a :: b :: t`, provided `r a b`. -/
  | swap (l t : List α) (a b : α) (h : r a b) : SwapStep r (l ++ a :: b :: t) (l ++ b :: a :: t)

variable {n : ℕ} {X : Type*}

/-- **Swappable operations.** Two schedule operations are swappable when they belong to
different transactions and do not conflict. -/
def Op.Swappable (a b : Op n X) : Prop := a.txn ≠ b.txn ∧ ¬ a.Conflicts b

/-- **Swappable means order-irrelevant**: neither the same transaction nor a conflict. -/
theorem Op.swappable_iff_not_orderMatters {a b : Op n X} :
    a.Swappable b ↔ ¬ a.OrderMatters b := by
  simp [Op.Swappable, Op.OrderMatters]

/-- **Adjacent swap of a schedule.** `AdjSwap s s'`: the schedule `s'` is `s` with two adjacent
operations exchanged that belong to different transactions and do not conflict. -/
abbrev AdjSwap : List (Op n X) → List (Op n X) → Prop := SwapStep Op.Swappable

/-- **Swappability is symmetric.** If `a` and `b` are swappable, so are `b` and `a`. -/
theorem Op.Swappable.symm {a b : Op n X} (h : a.Swappable b) :
    b.Swappable a :=
  ⟨fun h' => h.1 h'.symm, fun hc => h.2 (Op.Conflicts.symm hc)⟩

/-- **A swap step is a permutation**, for any relation `r`. -/
theorem SwapStep.perm {α : Type*} {r : α → α → Prop} {l l' : List α}
    (h : SwapStep r l l') : l.Perm l' := by
  obtain ⟨l, t, a, b, -⟩ := h
  exact List.Perm.append_left l (List.Perm.swap b a t)

/-- An adjacent swap reverses. -/
private theorem adjSwap_symm {s s' : List (Op n X)} (h : AdjSwap s s') :
    AdjSwap s' s := by
  obtain ⟨l, t, a, b, hswap⟩ := h
  exact SwapStep.swap l t b a (Op.Swappable.symm hswap)

/-- **Swap reachability reverses.** If `s'` is reachable from `s` by adjacent swaps, then `s` is
reachable from `s'`. -/
theorem reflTransGen_adjSwap_symm {s s' : List (Op n X)}
    (h : Relation.ReflTransGen AdjSwap s s') :
    Relation.ReflTransGen AdjSwap s' s := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (adjSwap_symm hstep) ih

/-- Swap reachability lifts under cons. -/
private theorem reflTransGen_adjSwap_cons {x : Op n X} {a b : List (Op n X)}
    (h : Relation.ReflTransGen AdjSwap a b) :
    Relation.ReflTransGen AdjSwap (x :: a) (x :: b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    revert ih
    obtain ⟨l, t, p, q, hswap⟩ := hstep
    intro ih
    refine Relation.ReflTransGen.tail ih ?_
    exact SwapStep.swap (x :: l) t p q hswap

/-- **Conflict equivalence is reflexive.** -/
theorem ConflictEquiv.refl (s : List (Op n X)) : ConflictEquiv s s :=
  ⟨List.Perm.refl _, fun _ _ _ => Iff.rfl⟩

/-- **Conflict equivalence is transitive.** -/
theorem ConflictEquiv.trans {s s' s'' : List (Op n X)}
    (h1 : ConflictEquiv s s') (h2 : ConflictEquiv s' s'') : ConflictEquiv s s'' :=
  ⟨h1.1.trans h2.1, fun a b hab => (h1.2 a b hab).trans (h2.2 a b hab)⟩

/-- A duplicate-free list holds a pair in at most one order. -/
private theorem not_pair_sublist_both {α : Type*} {a b : α} :
    ∀ {l : List α}, l.Nodup → List.Sublist [a, b] l → List.Sublist [b, a] l → False
  | [], _, h, _ => by simp at h
  | c :: l, hnd, h₁, h₂ => by
    have hc : c ∉ l := (List.nodup_cons.mp hnd).1
    rw [List.sublist_cons_iff] at h₁ h₂
    rcases h₁ with h₁ | ⟨r, hr, h₁⟩
    · rcases h₂ with h₂ | ⟨r', hr', h₂⟩
      · exact not_pair_sublist_both (List.nodup_cons.mp hnd).2 h₁ h₂
      · simp only [List.cons.injEq] at hr'
        obtain ⟨rfl, rfl⟩ := hr'
        exact hc (h₁.subset (by simp))
    · simp only [List.cons.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      rcases h₂ with h₂ | ⟨r', hr', -⟩
      · exact hc (h₂.subset (by simp))
      · simp only [List.cons.injEq] at hr'
        obtain ⟨rfl, rfl⟩ := hr'
        exact hc (List.singleton_sublist.mp h₁)

/-- A pair is a sublist exactly at increasing positions. -/
private theorem pair_sublist_iff_getElem? {α : Type*} {x y : α} {m : List α} :
    List.Sublist [x, y] m ↔ ∃ (p q : ℕ), p < q ∧ m[p]? = some x ∧ m[q]? = some y := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := List.sublist_iff_exists_orderEmbedding_getElem?_eq.mp h
    exact ⟨f 0, f 1, f.strictMono Nat.zero_lt_one, by simpa using (hf 0).symm,
      by simpa using (hf 1).symm⟩
  · rintro ⟨p, q, hpq, hpx, hqy⟩
    obtain ⟨hplen, hpxv⟩ := List.getElem?_eq_some_iff.mp hpx
    have hqy' : (m.drop (p + 1))[q - (p + 1)]? = some y := by
      rw [List.getElem?_drop, show p + 1 + (q - (p + 1)) = q by omega, hqy]
    have hymem : y ∈ m.drop (p + 1) := List.mem_of_getElem? hqy'
    have hsub : List.Sublist [x, y] (x :: m.drop (p + 1)) :=
      List.cons_sublist_cons.mpr (List.singleton_sublist.mpr hymem)
    have hsplit : m.take p ++ x :: m.drop (p + 1) = m := by
      rw [← hpxv, List.getElem_cons_drop hplen, List.take_append_drop]
    rw [← hsplit]
    exact List.Sublist.append (List.nil_sublist _) hsub

/-- A swap preserves the order of every pair except the swapped one. The swapped pair is not
order-relevant, so the order condition of conflict equivalence is unaffected. -/
private theorem adjSwap_order_iff {l t : List (Op n X)} {a b x y : Op n X}
    (hnom : ¬ a.OrderMatters b) (hom : x.OrderMatters y) :
    List.Sublist [x, y] (l ++ a :: b :: t) ↔
      List.Sublist [x, y] (l ++ b :: a :: t) := by
  rw [pair_sublist_iff_getElem?, pair_sublist_iff_getElem?]
  have sk : (l ++ a :: b :: t)[l.length]? = some a := by
    rw [List.getElem?_append, ite_eq_right (lt_irrefl _), Nat.sub_self,
      List.getElem?_cons_zero]
  have sk' : (l ++ b :: a :: t)[l.length]? = some b := by
    rw [List.getElem?_append, ite_eq_right (lt_irrefl _), Nat.sub_self,
      List.getElem?_cons_zero]
  have sk1 : (l ++ a :: b :: t)[l.length + 1]? = some b := by
    rw [List.getElem?_append, ite_eq_right (by omega),
      show l.length + 1 - l.length = 1 by omega]
    change (a :: b :: t)[0 + 1]? = some b
    rw [List.getElem?_cons_succ, List.getElem?_cons_zero]
  have sk1' : (l ++ b :: a :: t)[l.length + 1]? = some a := by
    rw [List.getElem?_append, ite_eq_right (by omega),
      show l.length + 1 - l.length = 1 by omega]
    change (b :: a :: t)[0 + 1]? = some a
    rw [List.getElem?_cons_succ, List.getElem?_cons_zero]
  have seq : ∀ p, p ≠ l.length → p ≠ l.length + 1 →
      (l ++ a :: b :: t)[p]? = (l ++ b :: a :: t)[p]? := by
    intro p hp1 hp2
    rw [List.getElem?_append, List.getElem?_append]
    by_cases hplt : p < l.length
    · rw [ite_eq_left hplt, ite_eq_left hplt]
    · rw [ite_eq_right hplt, ite_eq_right hplt]
      have hj : p - l.length = (p - l.length - 2) + 2 := by omega
      rw [hj]
      change (a :: b :: t)[((p - l.length - 2) + 1) + 1]? =
        (b :: a :: t)[((p - l.length - 2) + 1) + 1]?
      rw [List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ]
  set φ : ℕ → ℕ := fun p => if p = l.length then l.length + 1 else
    if p = l.length + 1 then l.length else p with hφ
  have hφval : ∀ p, (l ++ b :: a :: t)[φ p]? = (l ++ a :: b :: t)[p]? := by
    intro p
    by_cases hp1 : p = l.length
    · subst hp1
      have e : φ l.length = l.length + 1 := by simp [hφ]
      rw [e, sk1', sk]
    · by_cases hp2 : p = l.length + 1
      · subst hp2
        have e : φ (l.length + 1) = l.length := by simp [hφ]
        rw [e, sk', sk1]
      · have e : φ p = p := by simp [hφ, hp1, hp2]
        rw [e]
        exact (seq p hp1 hp2).symm
  have hφlt : ∀ p q, p < q → ¬ (p = l.length ∧ q = l.length + 1) → φ p < φ q := by
    intro p q hpq hne
    have e1 : φ p = if p = l.length then l.length + 1 else
      if p = l.length + 1 then l.length else p := by simp only [hφ]
    have e2 : φ q = if q = l.length then l.length + 1 else
      if q = l.length + 1 then l.length else q := by simp only [hφ]
    rw [e1, e2]
    by_cases hp1 : p = l.length <;> by_cases hp2 : p = l.length + 1 <;>
      by_cases hq1 : q = l.length <;> by_cases hq2 : q = l.length + 1 <;>
      simp_all <;> omega
  have hφinv : ∀ p, φ (φ p) = p := by
    intro p
    by_cases hp1 : p = l.length
    · subst hp1
      have e : φ l.length = l.length + 1 := by simp [hφ]
      rw [e]
      have e2 : φ (l.length + 1) = l.length := by simp [hφ]
      exact e2
    · by_cases hp2 : p = l.length + 1
      · subst hp2
        have e : φ (l.length + 1) = l.length := by simp [hφ]
        rw [e]
        have e2 : φ l.length = l.length + 1 := by simp [hφ]
        exact e2
      · have e : φ p = p := by simp [hφ, hp1, hp2]
        rw [e, e]
  constructor
  · rintro ⟨p, q, hpq, hpx, hqy⟩
    by_cases hkk : p = l.length ∧ q = l.length + 1
    · obtain ⟨rfl, rfl⟩ := hkk
      have hx : x = a := by
        have h := sk
        rw [hpx] at h
        simpa using h
      have hy : y = b := by
        have h := sk1
        rw [hqy] at h
        simpa using h
      subst hx
      subst hy
      exact absurd hom hnom
    · exact ⟨φ p, φ q, hφlt p q hpq hkk, by rw [hφval]; exact hpx,
        by rw [hφval]; exact hqy⟩
  · rintro ⟨p, q, hpq, hpx, hqy⟩
    by_cases hkk : p = l.length ∧ q = l.length + 1
    · obtain ⟨rfl, rfl⟩ := hkk
      have hx : x = b := by
        have h := sk'
        rw [hpx] at h
        simpa using h
      have hy : y = a := by
        have h := sk1'
        rw [hqy] at h
        simpa using h
      subst hx
      subst hy
      exact absurd hom.symm hnom
    · refine ⟨φ p, φ q, hφlt p q hpq hkk, ?_, ?_⟩
      · have h := hφval (φ p)
        rw [hφinv] at h
        rw [← h]
        exact hpx
      · have h := hφval (φ q)
        rw [hφinv] at h
        rw [← h]
        exact hqy

/-- One adjacent swap is a conflict equivalence. -/
private theorem adjSwap_conflictEquiv {m m' : List (Op n X)} (h : AdjSwap m m') :
    ConflictEquiv m m' := by
  obtain ⟨l, t, a, b, hswap⟩ := h
  exact ⟨SwapStep.perm (SwapStep.swap l t a b hswap),
    fun x y hom => adjSwap_order_iff (Op.swappable_iff_not_orderMatters.mp hswap) hom⟩

/-- **Swap reachability implies conflict equivalence.** If `s'` is reachable from `s` by adjacent
swaps, then `s'` is conflict-equivalent to `s`; no hypothesis on repeated operations is needed. -/
theorem conflictEquiv_of_reflTransGen_adjSwap {s s' : List (Op n X)}
    (h : Relation.ReflTransGen AdjSwap s s') : ConflictEquiv s s' := by
  induction h with
  | refl => exact ConflictEquiv.refl _
  | tail _ hstep ih => exact ConflictEquiv.trans ih (adjSwap_conflictEquiv hstep)

/-- Swap reachability is a permutation. -/
private theorem reflTransGen_adjSwap_perm {s s' : List (Op n X)}
    (h : Relation.ReflTransGen AdjSwap s s') : s.Perm s' :=
  (conflictEquiv_of_reflTransGen_adjSwap h).1

/-- Swap reachability preserves pair orders of order-relevant pairs. -/
private theorem reflTransGen_adjSwap_order {s s' : List (Op n X)}
    (h : Relation.ReflTransGen AdjSwap s s') (x y : Op n X) (hom : x.OrderMatters y) :
    List.Sublist [x, y] s ↔ List.Sublist [x, y] s' :=
  (conflictEquiv_of_reflTransGen_adjSwap h).2 x y hom

/-- Bubbling an element to the front by swaps. -/
private theorem bubble_front {x : Op n X} {l₁ l₂ : List (Op n X)} :
    (∀ y ∈ l₁, y.Swappable x) →
      Relation.ReflTransGen AdjSwap (l₁ ++ x :: l₂) (x :: l₁ ++ l₂) := by
  intro h
  revert h
  induction l₁ generalizing l₂ with
  | nil => intro _; exact Relation.ReflTransGen.refl
  | cons y l₁' ih =>
    intro h
    have hy : y.Swappable x := h y (by simp)
    have h' : ∀ z ∈ l₁', z.Swappable x := fun z hz => h z (by simp [hz])
    have h1 : Relation.ReflTransGen AdjSwap (l₁' ++ x :: l₂) (x :: l₁' ++ l₂) :=
      ih h'
    have h2 : Relation.ReflTransGen AdjSwap (y :: (l₁' ++ x :: l₂)) (y :: x :: l₁' ++ l₂) :=
      reflTransGen_adjSwap_cons h1
    have h3 : AdjSwap (y :: x :: l₁' ++ l₂) (x :: y :: l₁' ++ l₂) :=
      SwapStep.swap [] (l₁' ++ l₂) y x hy
    exact Relation.ReflTransGen.trans h2 (Relation.ReflTransGen.single h3)

/-- **Conflict equivalence is swap reachability.** For a schedule `s` in which no operation
occurs twice, a schedule `s'` is conflict-equivalent to `s` exactly when `s'` is reachable from
`s` by zero or more adjacent swaps of operations of different transactions that do not
conflict. -/
theorem conflictEquiv_iff_reflTransGen_adjSwap {s s' : List (Op n X)} (hs : s.Nodup) :
    ConflictEquiv s s' ↔ Relation.ReflTransGen AdjSwap s s' := by
  constructor
  · revert hs
    induction s generalizing s' with
    | nil =>
      intro _ hce
      obtain ⟨hperm, -⟩ := hce
      have hs'nil : s' = [] := (List.Perm.nil_eq hperm).symm
      subst hs'nil
      exact Relation.ReflTransGen.refl
    | cons x t ih =>
      intro hs hce
      obtain ⟨hperm, hord⟩ := hce
      have hnd_t : t.Nodup := (List.nodup_cons.mp hs).2
      have hx_nmem : x ∉ t := (List.nodup_cons.mp hs).1
      have hs'_nd : s'.Nodup := hperm.nodup_iff.mp hs
      have hx_mem : x ∈ s' := hperm.subset (by simp)
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx_mem
      have hdisj := (List.nodup_append.mp hs'_nd).2.2
      have hsw : ∀ y ∈ l₁, y.Swappable x := by
        intro y hy
        have hy_ne : y ≠ x :=
          fun heq => hdisj x (by simpa [heq] using hy) x (by simp) rfl
        have hy_mem_s : y ∈ x :: t := hperm.symm.subset (by simp [hy])
        have hy_mem_t : y ∈ t := by simpa [hy_ne] using hy_mem_s
        have hxy_s : List.Sublist [x, y] (x :: t) :=
          List.cons_sublist_cons.mpr (List.singleton_sublist.mpr hy_mem_t)
        have hyx_s' : List.Sublist [y, x] (l₁ ++ x :: l₂) :=
          List.Sublist.append (List.singleton_sublist.mpr hy)
            (List.singleton_sublist.mpr (by simp))
        have hnom : ¬ x.OrderMatters y := by
          intro hom
          exact not_pair_sublist_both hs'_nd ((hord x y hom).mp hxy_s) hyx_s'
        exact Op.Swappable.symm (Op.swappable_iff_not_orderMatters.mpr hnom)
      have hbub : Relation.ReflTransGen AdjSwap (l₁ ++ x :: l₂) (x :: l₁ ++ l₂) :=
        bubble_front hsw
      have hperm_mid : (x :: t).Perm (x :: l₁ ++ l₂) :=
        hperm.trans (reflTransGen_adjSwap_perm hbub)
      have hperm_tail : t.Perm (l₁ ++ l₂) := List.Perm.cons_inv hperm_mid
      have hce_tail : ConflictEquiv t (l₁ ++ l₂) := by
        refine ⟨hperm_tail, fun a b hab => ?_⟩
        by_cases ha : a = x
        · rw [ha]
          have e1 : ¬ List.Sublist [x, b] t := fun h => hx_nmem (h.subset (by simp))
          have e2 : ¬ List.Sublist [x, b] (l₁ ++ l₂) := fun h =>
            hx_nmem (hperm_tail.symm.subset (h.subset (by simp)))
          simp [e1, e2]
        · by_cases hb : b = x
          · rw [hb]
            have e1 : ¬ List.Sublist [a, x] t := fun h => hx_nmem (h.subset (by simp))
            have e2 : ¬ List.Sublist [a, x] (l₁ ++ l₂) := fun h =>
              hx_nmem (hperm_tail.symm.subset (h.subset (by simp)))
            simp [e1, e2]
          · have c1 : List.Sublist [a, b] t ↔ List.Sublist [a, b] (x :: t) := by
              constructor
              · exact List.sublist_cons_of_sublist x
              · intro h
                rcases List.sublist_cons_iff.mp h with h' | ⟨r, heq, -⟩
                · exact h'
                · rw [List.cons.injEq] at heq
                  exact absurd heq.1 ha
            have c2 : List.Sublist [a, b] (l₁ ++ l₂) ↔
                List.Sublist [a, b] (x :: l₁ ++ l₂) := by
              constructor
              · exact List.sublist_cons_of_sublist x
              · intro h
                rcases List.sublist_cons_iff.mp h with h' | ⟨r, heq, -⟩
                · exact h'
                · rw [List.cons.injEq] at heq
                  exact absurd heq.1 ha
            have hmid : List.Sublist [a, b] (x :: t) ↔
                List.Sublist [a, b] (x :: l₁ ++ l₂) :=
              (hord a b hab).trans (reflTransGen_adjSwap_order hbub a b hab)
            exact c1.trans (hmid.trans c2.symm)
      have htail : Relation.ReflTransGen AdjSwap t (l₁ ++ l₂) := ih hnd_t hce_tail
      exact Relation.ReflTransGen.trans (reflTransGen_adjSwap_cons htail)
        (reflTransGen_adjSwap_symm hbub)
  · intro hrtg
    exact conflictEquiv_of_reflTransGen_adjSwap hrtg

/-! ### Occurrence histories and their labeling -/

/-- **Operation of an occurrence history.** A transaction among $0, \dots, n - 1$, a read or
write access, and a data item of type $X$, with no occurrence identifier. A history may repeat
an operation value; each occurrence is a separate operation. -/
structure RawOp (n : ℕ) (X : Type*) where
  /-- The transaction performing the operation. -/
  txn : Fin n
  /-- Read or write. -/
  access : Access
  /-- The data item accessed. -/
  item : X
deriving DecidableEq

/-- **Conflicting history operations.** Two history operations conflict when they belong to
different transactions, access the same item, and at least one of them is a write. -/
def RawOp.Conflicts (a b : RawOp n X) : Prop :=
  a.txn ≠ b.txn ∧ a.item = b.item ∧ (a.access = .write ∨ b.access = .write)

/-- **Swappable history operations.** Two history operations are swappable when they belong to
different transactions and do not conflict. -/
def RawOp.Swappable (a b : RawOp n X) : Prop := a.txn ≠ b.txn ∧ ¬ a.Conflicts b

/-- **Labeling one operation.** The schedule operation with the transaction, access and item of
`o` and occurrence identifier `k`. -/
def RawOp.withStep (o : RawOp n X) (k : ℕ) : Op n X := ⟨o.txn, k, o.access, o.item⟩

/-- **Erasing the occurrence identifier.** The history operation with the transaction, access
and item of the schedule operation `o`. -/
def Op.erase (o : Op n X) : RawOp n X := ⟨o.txn, o.access, o.item⟩

/-- **Conflicts ignore identifiers**: they are decided on the erasures. -/
theorem Op.conflicts_iff_erase {a b : Op n X} : a.Conflicts b ↔ a.erase.Conflicts b.erase :=
  Iff.rfl

/-- **Swappability ignores identifiers**: it is decided on the erasures. -/
theorem Op.swappable_iff_erase {a b : Op n X} : a.Swappable b ↔ a.erase.Swappable b.erase :=
  Iff.rfl

/-- **Labeling from counters.** Gives each operation of a history the current value of its
transaction's counter in `c` as identifier, then increments that counter only. -/
def labelFrom (c : Fin n → ℕ) : List (RawOp n X) → List (Op n X)
  | [] => []
  | o :: h => o.withStep (c o.txn) :: labelFrom (Function.update c o.txn (c o.txn + 1)) h

/-- **Occurrence labeling.** The schedule giving the `k`-th operation (from `0`) of each
transaction in the history `h` the identifier `k`, keeping positions, transactions, accesses
and items. -/
def label (h : List (RawOp n X)) : List (Op n X) := labelFrom (fun _ => 0) h

/-- Positions in a labeling from counters: the counter plus earlier same-transaction operations. -/
private theorem getElem?_labelFrom (c : Fin n → ℕ) (h : List (RawOp n X)) (i : ℕ) :
    (labelFrom c h)[i]? = h[i]?.map fun o =>
      o.withStep (c o.txn + (h.take i).countP fun o' => decide (o'.txn = o.txn)) := by
  induction h generalizing c i with
  | nil => simp [labelFrom]
  | cons o h ih =>
    cases i with
    | zero => simp [labelFrom]
    | succ i =>
      have htake : (o :: h).take (i + 1) = o :: h.take i := rfl
      simp only [labelFrom, List.getElem?_cons_succ, htake, List.countP_cons]
      rw [ih]
      cases h[i]? with
      | none => rfl
      | some o' =>
        simp only [Option.map_some]
        congr 1
        congr 1
        by_cases heq : o'.txn = o.txn
        · have u1 : (Function.update c o.txn (c o.txn + 1)) o'.txn = c o.txn + 1 := by
            simp [heq]
          have c1 : (if decide (o.txn = o'.txn) = true then (1 : ℕ) else 0) = 1 := by
            simp [heq]
          rw [u1, c1, heq]
          omega
        · have heq' : o.txn ≠ o'.txn := fun h => heq h.symm
          have u1 : (Function.update c o.txn (c o.txn + 1)) o'.txn = c o'.txn := by
            simp [heq]
          have c1 : (if decide (o.txn = o'.txn) = true then (1 : ℕ) else 0) = 0 := by
            simp [heq']
          rw [u1, c1, Nat.add_zero]

/-- Steps in a labeling from counters are at least the counters. -/
private theorem le_step_of_mem_labelFrom {c : Fin n → ℕ} {h : List (RawOp n X)}
    {o' : Op n X} (hmem : o' ∈ labelFrom c h) : c o'.txn ≤ o'.step := by
  revert hmem
  induction h generalizing c with
  | nil => intro hmem; simp [labelFrom] at hmem
  | cons o h ih =>
    intro hmem
    simp only [labelFrom, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · simp [RawOp.withStep]
    · have h1 := ih hmem
      have h2 : c o'.txn ≤ (Function.update c o.txn (c o.txn + 1)) o'.txn := by
        by_cases heq : o'.txn = o.txn
        · have u : (Function.update c o.txn (c o.txn + 1)) o'.txn = c o.txn + 1 := by
            simp [heq]
          rw [u, heq]
          omega
        · have u : (Function.update c o.txn (c o.txn + 1)) o'.txn = c o'.txn := by
            simp [heq]
          rw [u]
      exact h2.trans h1

/-- Labelings from counters have no repetition. -/
private theorem nodup_labelFrom (c : Fin n → ℕ) (h : List (RawOp n X)) :
    (labelFrom c h).Nodup := by
  induction h generalizing c with
  | nil => simp [labelFrom]
  | cons o h ih =>
    simp only [labelFrom, List.nodup_cons]
    refine ⟨?_, ih _⟩
    intro hmem
    have hle := le_step_of_mem_labelFrom hmem
    simp only [RawOp.withStep] at hle
    have u : (Function.update c o.txn (c o.txn + 1)) o.txn = c o.txn + 1 := by simp
    rw [u] at hle
    omega

/-- Erasure inverts labeling from any counters. -/
private theorem map_erase_labelFrom (c : Fin n → ℕ) (h : List (RawOp n X)) :
    (labelFrom c h).map Op.erase = h := by
  induction h generalizing c with
  | nil => simp [labelFrom]
  | cons o h ih =>
    have hhead : Op.erase (o.withStep (c o.txn)) = o := rfl
    simp only [labelFrom, List.map_cons, hhead, ih]

/-- **The labeling by position.** At each position `i`, the labeling of `h` holds the operation
of `h` at `i` with identifier the number of earlier operations of the same transaction; both
sides are `none` past the end. -/
theorem getElem?_label (h : List (RawOp n X)) (i : ℕ) :
    (label h)[i]? =
      h[i]?.map fun o => o.withStep ((h.take i).countP fun o' => decide (o'.txn = o.txn)) := by
  have h := getElem?_labelFrom (fun _ => 0) h i
  simpa [label] using h

/-- **Labelings have no repetition.** The occurrence labeling of any history, even one with
repeated values, lists each operation at most once. -/
theorem nodup_label (h : List (RawOp n X)) : (label h).Nodup :=
  nodup_labelFrom _ h

/-- **Erasure inverts labeling.** Erasing the identifiers of the occurrence labeling of `h`
gives `h`. -/
theorem map_erase_label (h : List (RawOp n X)) : (label h).map Op.erase = h :=
  map_erase_labelFrom _ h

/-- Final counters after labeling a history. -/
private def counterAfter (c : Fin n → ℕ) : List (RawOp n X) → Fin n → ℕ
  | [] => c
  | o :: h => counterAfter (Function.update c o.txn (c o.txn + 1)) h

/-- Labeling preserves length. -/
private theorem length_labelFrom (c : Fin n → ℕ) (h : List (RawOp n X)) :
    (labelFrom c h).length = h.length := by
  induction h generalizing c with
  | nil => simp [labelFrom]
  | cons o h ih => simp only [labelFrom, List.length_cons, ih]

/-- Labeling splits over append. -/
private theorem labelFrom_append (c : Fin n → ℕ) (h₁ h₂ : List (RawOp n X)) :
    labelFrom c (h₁ ++ h₂) =
      labelFrom c h₁ ++ labelFrom (counterAfter c h₁) h₂ := by
  induction h₁ generalizing c with
  | nil => simp [labelFrom, counterAfter]
  | cons o h₁ ih =>
    simp only [List.cons_append, labelFrom]
    rw [ih, counterAfter]

/-- Labeling a swapped adjacent pair gives the swapped labeled pair, with the same tail
counters: operations of different transactions do not share counters. -/
private theorem labelFrom_swap_pair (c : Fin n → ℕ) {a b : RawOp n X}
    (hne : a.txn ≠ b.txn) (t : List (RawOp n X)) :
    ∃ c₂, labelFrom c (a :: b :: t) = a.withStep (c a.txn) :: b.withStep (c b.txn) ::
        labelFrom c₂ t ∧
      labelFrom c (b :: a :: t) = b.withStep (c b.txn) :: a.withStep (c a.txn) ::
        labelFrom c₂ t := by
  refine ⟨Function.update (Function.update c a.txn (c a.txn + 1)) b.txn (c b.txn + 1),
    ?_, ?_⟩
  · simp only [labelFrom]
    have u1 : (Function.update c a.txn (c a.txn + 1)) b.txn = c b.txn := by
      simp [Ne.symm hne]
    rw [u1]
  · simp only [labelFrom]
    have u2 : (Function.update c b.txn (c b.txn + 1)) a.txn = c a.txn := by simp [hne]
    rw [u2]
    have hc := Function.update_comm hne (c a.txn + 1) (c b.txn + 1) c
    rw [← hc]

/-- **Labeling commutes with swaps.** If the history `h'` is `h` with two adjacent swappable
operations exchanged, then the labeling of `h'` is obtained from the labeling of `h` by an
adjacent swap of two swappable operations. -/
theorem adjSwap_label {h h' : List (RawOp n X)} (hs : SwapStep RawOp.Swappable h h') :
    AdjSwap (label h) (label h') := by
  obtain ⟨l, t, a, b, hswap⟩ := hs
  have hne : a.txn ≠ b.txn := hswap.1
  set c₁ : Fin n → ℕ := counterAfter (fun _ => 0) l with hc₁
  obtain ⟨c₂, eAB, eBA⟩ := labelFrom_swap_pair c₁ hne t
  have hL : label (l ++ a :: b :: t) = labelFrom (fun _ => 0) l ++
      a.withStep (c₁ a.txn) :: b.withStep (c₁ b.txn) :: labelFrom c₂ t := by
    simp only [label, labelFrom_append]
    rw [← hc₁, eAB]
  have hL' : label (l ++ b :: a :: t) = labelFrom (fun _ => 0) l ++
      b.withStep (c₁ b.txn) :: a.withStep (c₁ a.txn) :: labelFrom c₂ t := by
    simp only [label, labelFrom_append]
    rw [← hc₁, eBA]
  have hA : (a.withStep (c₁ a.txn)).Swappable (b.withStep (c₁ b.txn)) := by
    refine ⟨?_, ?_⟩
    · have h1 : (a.withStep (c₁ a.txn)).txn = a.txn := rfl
      have h2 : (b.withStep (c₁ b.txn)).txn = b.txn := rfl
      rw [h1, h2]
      exact hne
    · intro hc
      have hc' : a.Conflicts b := Op.conflicts_iff_erase.mp hc
      exact hswap.2 hc'
  rw [hL, hL']
  exact SwapStep.swap _ _ _ _ hA

/-- **Swap equivalence of histories.** `h'` is reachable from `h` by zero or more exchanges of
two adjacent history operations of different transactions that do not conflict. -/
def SwapEquiv (h h' : List (RawOp n X)) : Prop :=
  Relation.ReflTransGen (SwapStep RawOp.Swappable) h h'

/-- One adjacent swap out of a labeling comes from a history swap. -/
private theorem exists_swap_of_adjSwap_label {h : List (RawOp n X)}
    {s' : List (Op n X)} (hstep : AdjSwap (label h) s') :
    ∃ h'', s' = label h'' ∧ SwapStep RawOp.Swappable h h'' := by
  revert hstep
  generalize hlabel : label h = m
  intro hstep
  obtain ⟨L, T, A, B, hswap⟩ := hstep
  have hL : label h = L ++ A :: B :: T := hlabel
  have hlen : h.length = L.length + 2 + T.length := by
    have e := congrArg List.length hL
    simp only [label, length_labelFrom, List.length_append, List.length_cons] at e
    omega
  have hle : L.length ≤ h.length := by omega
  have htake_len : (h.take L.length).length = L.length := by
    rw [List.length_take, Nat.min_eq_left hle]
  have hsplit_label : label h = labelFrom (fun _ => 0) (h.take L.length) ++
      labelFrom (counterAfter (fun _ => 0) (h.take L.length)) (h.drop L.length) := by
    have e := labelFrom_append (fun _ => 0) (h.take L.length) (h.drop L.length)
    rwa [List.take_append_drop] at e
  have hsplit : labelFrom (fun _ => 0) (h.take L.length) ++
      labelFrom (counterAfter (fun _ => 0) (h.take L.length)) (h.drop L.length) =
      L ++ A :: B :: T := hsplit_label.symm.trans hL
  have hXlen : (labelFrom (fun _ => 0) (h.take L.length)).length = L.length := by
    rw [length_labelFrom, htake_len]
  have hX : labelFrom (fun _ => 0) (h.take L.length) = L := by
    have e := congrArg
      (List.take (labelFrom (fun _ => 0) (h.take L.length)).length) hsplit
    rw [List.take_left, hXlen, List.take_left] at e
    exact e
  have hY : labelFrom (counterAfter (fun _ => 0) (h.take L.length)) (h.drop L.length) =
      A :: B :: T := by
    have e := congrArg
      (List.drop (labelFrom (fun _ => 0) (h.take L.length)).length) hsplit
    rw [List.drop_left, hXlen, List.drop_left] at e
    exact e
  set l' : List (RawOp n X) := h.take L.length with hl'
  set c' : Fin n → ℕ := counterAfter (fun _ => 0) l' with hc'
  revert hY
  generalize hdh1 : h.drop L.length = m
  intro hY
  cases m with
  | nil =>
    simp [labelFrom] at hY
  | cons d h₂ =>
    simp only [labelFrom, List.cons.injEq] at hY
    obtain ⟨hAeq, hY2⟩ := hY
    cases h₂ with
    | nil =>
      simp [labelFrom] at hY2
    | cons e h₃ =>
      simp only [labelFrom, List.cons.injEq] at hY2
      obtain ⟨hBeq, hT⟩ := hY2
      have hdtxn : d.txn = A.txn := by rw [← hAeq]; rfl
      have hetxn : e.txn = B.txn := by rw [← hBeq]; rfl
      have hd_erase : A.erase = d := by rw [← hAeq]; rfl
      have he_erase : B.erase = e := by rw [← hBeq]; rfl
      have hswap'' : d.Swappable e := by
        refine ⟨?_, ?_⟩
        · rw [hdtxn, hetxn]
          exact hswap.1
        · intro hc
          have hcAB : A.Conflicts B :=
            Op.conflicts_iff_erase.mpr (by rw [hd_erase, he_erase]; exact hc)
          exact hswap.2 hcAB
      have hde : d.txn ≠ e.txn := hswap''.1
      obtain ⟨c₂, eAB', eBA'⟩ := labelFrom_swap_pair c' hde h₃
      have hY' : labelFrom c' (d :: e :: h₃) = A :: B :: T := by
        simp only [labelFrom]
        rw [hAeq, hBeq, hT]
      rw [eAB'] at hY'
      simp only [List.cons.injEq] at hY'
      obtain ⟨_, hB'', hT''⟩ := hY'
      have hlabel'' : label (l' ++ e :: d :: h₃) = L ++ B :: A :: T := by
        simp only [label, labelFrom_append]
        rw [← hc', hX, eBA', hB'', hAeq, hT'']
      have hsplit2 : h = l' ++ d :: e :: h₃ := by
        conv_lhs => rw [← List.take_append_drop L.length h]
        rw [← hl', hdh1]
      refine ⟨l' ++ e :: d :: h₃, ?_, ?_⟩
      · exact hlabel''.symm
      · rw [hsplit2]
        exact SwapStep.swap _ _ _ _ hswap''

/-- Adjacent swaps out of a labeling come from history swaps. -/
private theorem exists_swap_of_reflTransGen_label {h : List (RawOp n X)}
    {s' : List (Op n X)} (hpath : Relation.ReflTransGen AdjSwap (label h) s') :
    ∃ h'', s' = label h'' ∧ SwapEquiv h h'' := by
  induction hpath with
  | refl => exact ⟨h, rfl, Relation.ReflTransGen.refl⟩
  | tail _ hstep ih =>
    obtain ⟨h'', rfl, hss⟩ := ih
    obtain ⟨h''', rfl, hstep'⟩ := exists_swap_of_adjSwap_label hstep
    exact ⟨h''', rfl, Relation.ReflTransGen.tail hss hstep'⟩

/-- **Swap reachability through the labeling.** The history `h'` is swap-equivalent to `h`
exactly when the labeling of `h'` is reachable from that of `h` by adjacent swaps. -/
theorem swapEquiv_iff_reflTransGen_label {h h' : List (RawOp n X)} :
    SwapEquiv h h' ↔ Relation.ReflTransGen AdjSwap (label h) (label h') := by
  constructor
  · intro hss
    induction hss with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (adjSwap_label hstep)
  · intro hrtg
    obtain ⟨h'', hs', hss⟩ := exists_swap_of_reflTransGen_label hrtg
    have heq : h'' = h' := by
      have e1 := congrArg (List.map Op.erase) hs'
      rw [map_erase_label, map_erase_label] at e1
      exact e1.symm
    subst heq
    exact hss

/-- **Swap equivalence of histories is symmetric.** If `h'` is swap-equivalent to `h`, then `h`
is swap-equivalent to `h'`. -/
theorem SwapEquiv.symm {h h' : List (RawOp n X)} (hs : SwapEquiv h h') : SwapEquiv h' h :=
  swapEquiv_iff_reflTransGen_label.mpr
    (reflTransGen_adjSwap_symm (swapEquiv_iff_reflTransGen_label.mp hs))

/-- **Transaction order in a history.** Transaction `i` precedes transaction `j` in `h` when
every position of `h` holding an operation of `i` is smaller than every position holding an
operation of `j`. -/
def HistoryTxnBefore (h : List (RawOp n X)) (i j : Fin n) : Prop :=
  ∀ (p q : ℕ) (a b : RawOp n X), h[p]? = some a → h[q]? = some b → a.txn = i → b.txn = j →
    p < q

/-- **Serial history.** For any two distinct transactions, all occurrences of operations of one
precede all occurrences of operations of the other in `h`. -/
def IsSerialHistory (h : List (RawOp n X)) : Prop :=
  ∀ i j, i ≠ j → HistoryTxnBefore h i j ∨ HistoryTxnBefore h j i

/-- Labeled positions come from history positions. -/
private theorem exists_rawOp_of_mem_label {h : List (RawOp n X)} {A : Op n X} {p : ℕ}
    (hp : (label h)[p]? = some A) :
    ∃ a, h[p]? = some a ∧ A.txn = a.txn ∧ A.erase = a := by
  have hA := getElem?_label h p
  rw [hp] at hA
  revert hA
  cases h[p]? with
  | none =>
    intro hA
    simp at hA
  | some a =>
    intro hA
    simp only [Option.map_some] at hA
    have hAeq : A = a.withStep ((h.take p).countP fun o' => decide (o'.txn = a.txn)) := by
      simpa using hA
    exact ⟨a, rfl, by rw [hAeq]; rfl, by rw [hAeq]; rfl⟩

/-- Transaction order transfers through the labeling. -/
private theorem txnBefore_label_iff (h : List (RawOp n X)) (i j : Fin n) :
    TxnBefore (label h) i j ↔ HistoryTxnBefore h i j := by
  constructor
  · intro htb p q a b hpa hqb hai hbj
    have hA := getElem?_label h p
    rw [hpa] at hA
    simp only [Option.map_some] at hA
    have hB := getElem?_label h q
    rw [hqb] at hB
    simp only [Option.map_some] at hB
    have hsub := htb _ (List.mem_of_getElem? hA) _ (List.mem_of_getElem? hB) hai hbj
    obtain ⟨p', q', hpq, hp'A, hq'B⟩ := pair_sublist_iff_getElem?.mp hsub
    have hplen : p < (label h).length := (List.getElem?_eq_some_iff.mp hA).1
    have hqlen : q < (label h).length := (List.getElem?_eq_some_iff.mp hB).1
    have hpp' : p = p' :=
      (List.Nodup.getElem?_inj hplen (nodup_label h)).mp (hA.trans hp'A.symm)
    have hqq' : q = q' :=
      (List.Nodup.getElem?_inj hqlen (nodup_label h)).mp (hB.trans hq'B.symm)
    omega
  · intro htb A hAm B hBm hAi hBj
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hAm
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hBm
    obtain ⟨a, hpa, hAtxn, -⟩ := exists_rawOp_of_mem_label hp
    obtain ⟨b, hqb, hBtxn, -⟩ := exists_rawOp_of_mem_label hq
    have hpq := htb p q a b hpa hqb (hAtxn.symm.trans hAi) (hBtxn.symm.trans hBj)
    exact pair_sublist_iff_getElem?.mpr ⟨p, q, hpq, hp, hq⟩

/-- **Seriality through the labeling**: `label h` is serial iff `h` is a serial history. -/
theorem isSerial_label_iff (h : List (RawOp n X)) : IsSerial (label h) ↔ IsSerialHistory h := by
  simp only [IsSerial, IsSerialHistory]
  constructor
  · intro hser i j hij
    rcases hser i j hij with htb | htb
    · exact Or.inl ((txnBefore_label_iff h i j).mp htb)
    · exact Or.inr ((txnBefore_label_iff h j i).mp htb)
  · intro hser i j hij
    rcases hser i j hij with htb | htb
    · exact Or.inl ((txnBefore_label_iff h i j).mpr htb)
    · exact Or.inr ((txnBefore_label_iff h j i).mpr htb)

/-- **Precedence edge of a history.** Some position of `h` holds an operation of `i` and a later
position holds an operation of `j` that conflicts with it. -/
def HistoryPrecedenceEdge (h : List (RawOp n X)) (i j : Fin n) : Prop :=
  ∃ (p q : ℕ) (a b : RawOp n X), p < q ∧ h[p]? = some a ∧ h[q]? = some b ∧ a.txn = i ∧
    b.txn = j ∧ a.Conflicts b

/-- **Precedence edges through the labeling**: `label h` and `h` have the same edges. -/
theorem precedenceEdge_label_iff (h : List (RawOp n X)) (i j : Fin n) :
    PrecedenceEdge (label h) i j ↔ HistoryPrecedenceEdge h i j := by
  constructor
  · rintro ⟨A, _, B, _, hAi, hBj, hAB, hsub⟩
    obtain ⟨p, q, hpq, hpA, hqB⟩ := pair_sublist_iff_getElem?.mp hsub
    obtain ⟨a, hpa, hAtxn, hAer⟩ := exists_rawOp_of_mem_label hpA
    obtain ⟨b, hqb, hBtxn, hBer⟩ := exists_rawOp_of_mem_label hqB
    have hc : a.Conflicts b := by
      have h := Op.conflicts_iff_erase.mp hAB
      rw [hAer, hBer] at h
      exact h
    exact ⟨p, q, a, b, hpq, hpa, hqb, hAtxn.symm.trans hAi, hBtxn.symm.trans hBj, hc⟩
  · rintro ⟨p, q, a, b, hpq, hpa, hqb, hai, hbj, hab⟩
    have hA := getElem?_label h p
    rw [hpa] at hA
    simp only [Option.map_some] at hA
    have hB := getElem?_label h q
    rw [hqb] at hB
    simp only [Option.map_some] at hB
    refine ⟨_, List.mem_of_getElem? hA, _, List.mem_of_getElem? hB, hai, hbj,
      Op.conflicts_iff_erase.mpr hab, pair_sublist_iff_getElem?.mpr ⟨p, q, hpq, hA, hB⟩⟩

/-! ### Locked schedules -/

/-- **Relabeling from counters.** Gives each read or write of a locked schedule the current
value of its transaction's counter in `c` as identifier, then increments that counter; lock
requests and releases are kept and leave the counters unchanged. -/
def relabelFrom (c : Fin n → ℕ) : List (Action n X) → List (Action n X)
  | [] => []
  | .op o :: s =>
    .op (o.erase.withStep (c o.txn)) :: relabelFrom (Function.update c o.txn (c o.txn + 1)) s
  | .lock t x m :: s => .lock t x m :: relabelFrom c s
  | .unlock t x :: s => .unlock t x :: relabelFrom c s

/-- **Occurrence relabeling of a locked schedule.** Gives the `k`-th read or write (from `0`,
counting reads and writes only) of each transaction the identifier `k`; every lock request,
release and position is unchanged. -/
def relabel (s : List (Action n X)) : List (Action n X) := relabelFrom (fun _ => 0) s

/-- **Forgetting an identifier**: a read or write gets identifier `0`; lock actions stay. -/
def Action.forgetStep : Action n X → Action n X
  | .op o => .op { o with step := 0 }
  | .lock t x m => .lock t x m
  | .unlock t x => .unlock t x

/-- Forgetting identifiers after relabeling from any counters gives the same result as
forgetting them alone. -/
private theorem map_forgetStep_relabelFrom (c : Fin n → ℕ) (s : List (Action n X)) :
    (relabelFrom c s).map Action.forgetStep = s.map Action.forgetStep := by
  induction s generalizing c with
  | nil => simp [relabelFrom]
  | cons a s ih =>
    cases a with
    | op o =>
      have hhead : Action.forgetStep (.op (o.erase.withStep (c o.txn))) =
          Action.forgetStep (.op o) := rfl
      simp only [relabelFrom, List.map_cons, hhead, ih]
    | lock t x m => simp only [relabelFrom, List.map_cons, Action.forgetStep, ih]
    | unlock t x => simp only [relabelFrom, List.map_cons, Action.forgetStep, ih]

/-- Relabeling preserves length. -/
private theorem length_relabelFrom (c : Fin n → ℕ) (s : List (Action n X)) :
    (relabelFrom c s).length = s.length := by
  induction s generalizing c with
  | nil => simp [relabelFrom]
  | cons a s ih =>
    cases a with
    | op o => simp only [relabelFrom, List.length_cons, ih]
    | lock t x m => simp only [relabelFrom, List.length_cons, ih]
    | unlock t x => simp only [relabelFrom, List.length_cons, ih]

/-- Relabeling preserves positions up to forgotten identifiers. -/
private theorem getElem?_forgetStep_relabelFrom (c : Fin n → ℕ) (s : List (Action n X))
    (i : ℕ) :
    ((relabelFrom c s)[i]?.map Action.forgetStep) = (s[i]?.map Action.forgetStep) := by
  have hmap := map_forgetStep_relabelFrom c s
  rw [← List.getElem?_map, hmap, List.getElem?_map]

/-- Relabeled reads and writes come from original ones. -/
private theorem exists_op_of_getElem?_relabelFrom {c : Fin n → ℕ} {s : List (Action n X)}
    {i : ℕ} {o : Op n X} (h : (relabelFrom c s)[i]? = some (.op o)) :
    ∃ o', s[i]? = some (.op o') ∧ o'.txn = o.txn ∧ o'.access = o.access ∧
      o'.item = o.item := by
  have hmap := getElem?_forgetStep_relabelFrom c s i
  rw [h] at hmap
  simp only [Option.map_some] at hmap
  have hne : s[i]? ≠ none := by
    intro hz
    rw [hz] at hmap
    simp at hmap
  obtain ⟨a, hs⟩ := Option.ne_none_iff_exists.mp hne
  rw [← hs] at hmap
  simp only [Option.map_some, Option.some.injEq] at hmap
  cases a with
  | op o' =>
    simp only [Action.forgetStep, Action.op.injEq, Op.mk.injEq] at hmap
    obtain ⟨htxn, -, hacc, hitem⟩ := hmap
    exact ⟨o', hs.symm, htxn.symm, hacc.symm, hitem.symm⟩
  | lock t x m =>
    simp [Action.forgetStep] at hmap
  | unlock t x =>
    simp [Action.forgetStep] at hmap

/-- Original reads and writes come from relabeled ones. -/
private theorem exists_op_of_getElem?_relabelFrom' {c : Fin n → ℕ} {s : List (Action n X)}
    {i : ℕ} {o' : Op n X} (h : s[i]? = some (.op o')) :
    ∃ o, (relabelFrom c s)[i]? = some (.op o) ∧ o.txn = o'.txn ∧ o.access = o'.access ∧
      o.item = o'.item := by
  have hmap := getElem?_forgetStep_relabelFrom c s i
  rw [h] at hmap
  simp only [Option.map_some] at hmap
  have hne : (relabelFrom c s)[i]? ≠ none := by
    intro hz
    rw [hz] at hmap
    simp at hmap
  obtain ⟨b, hs⟩ := Option.ne_none_iff_exists.mp hne
  rw [← hs] at hmap
  simp only [Option.map_some, Option.some.injEq] at hmap
  cases b with
  | op o =>
    simp only [Action.forgetStep, Action.op.injEq, Op.mk.injEq] at hmap
    obtain ⟨htxn, -, hacc, hitem⟩ := hmap
    exact ⟨o, hs.symm, htxn, hacc, hitem⟩
  | lock t x m =>
    simp [Action.forgetStep] at hmap
  | unlock t x =>
    simp [Action.forgetStep] at hmap

/-- Relabeled lock requests are the same requests. -/
private theorem getElem?_lock_relabelFrom_iff {c : Fin n → ℕ} {s : List (Action n X)}
    {i : ℕ} {t : Fin n} {x : X} {m : LockMode} :
    (relabelFrom c s)[i]? = some (.lock t x m) ↔ s[i]? = some (.lock t x m) := by
  have hmap := getElem?_forgetStep_relabelFrom c s i
  constructor
  · intro h
    rw [h] at hmap
    simp only [Option.map_some] at hmap
    have hne : s[i]? ≠ none := by
      intro hz
      rw [hz] at hmap
      simp at hmap
    obtain ⟨a, hs⟩ := Option.ne_none_iff_exists.mp hne
    rw [← hs] at hmap
    simp only [Option.map_some, Option.some.injEq] at hmap
    cases a with
    | op o => simp [Action.forgetStep] at hmap
    | lock t' x' m' =>
      simp only [Action.forgetStep, Action.lock.injEq] at hmap
      obtain ⟨rfl, rfl, rfl⟩ := hmap
      exact hs.symm
    | unlock t' x => simp [Action.forgetStep] at hmap
  · intro h
    rw [h] at hmap
    simp only [Option.map_some] at hmap
    have hne : (relabelFrom c s)[i]? ≠ none := by
      intro hz
      rw [hz] at hmap
      simp at hmap
    obtain ⟨b, hs⟩ := Option.ne_none_iff_exists.mp hne
    rw [← hs] at hmap
    simp only [Option.map_some, Option.some.injEq] at hmap
    cases b with
    | op o => simp [Action.forgetStep] at hmap
    | lock t' x' m' =>
      simp only [Action.forgetStep, Action.lock.injEq] at hmap
      obtain ⟨rfl, rfl, rfl⟩ := hmap
      exact hs.symm
    | unlock t x => simp [Action.forgetStep] at hmap

/-- Relabeled releases are the same releases. -/
private theorem getElem?_unlock_relabelFrom_iff {c : Fin n → ℕ} {s : List (Action n X)}
    {i : ℕ} {t : Fin n} {x : X} :
    (relabelFrom c s)[i]? = some (.unlock t x) ↔ s[i]? = some (.unlock t x) := by
  have hmap := getElem?_forgetStep_relabelFrom c s i
  constructor
  · intro h
    rw [h] at hmap
    simp only [Option.map_some] at hmap
    have hne : s[i]? ≠ none := by
      intro hz
      rw [hz] at hmap
      simp at hmap
    obtain ⟨a, hs⟩ := Option.ne_none_iff_exists.mp hne
    rw [← hs] at hmap
    simp only [Option.map_some, Option.some.injEq] at hmap
    cases a with
    | op o => simp [Action.forgetStep] at hmap
    | lock t x m => simp [Action.forgetStep] at hmap
    | unlock t' x' =>
      simp only [Action.forgetStep, Action.unlock.injEq] at hmap
      obtain ⟨rfl, rfl⟩ := hmap
      exact hs.symm
  · intro h
    rw [h] at hmap
    simp only [Option.map_some] at hmap
    have hne : (relabelFrom c s)[i]? ≠ none := by
      intro hz
      rw [hz] at hmap
      simp at hmap
    obtain ⟨b, hs⟩ := Option.ne_none_iff_exists.mp hne
    rw [← hs] at hmap
    simp only [Option.map_some, Option.some.injEq] at hmap
    cases b with
    | op o => simp [Action.forgetStep] at hmap
    | lock t x m => simp [Action.forgetStep] at hmap
    | unlock t' x' =>
      simp only [Action.forgetStep, Action.unlock.injEq] at hmap
      obtain ⟨rfl, rfl⟩ := hmap
      exact hs.symm

/-- Relabeling preserves holding a lock. -/
private theorem holdsBefore_relabelFrom_iff {c : Fin n → ℕ} {s : List (Action n X)}
    {t : Fin n} {x : X} {m : LockMode} {p : ℕ} :
    HoldsBefore (relabelFrom c s) t x m p ↔ HoldsBefore s t x m p := by
  simp only [HoldsBefore, getElem?_lock_relabelFrom_iff, getElem?_unlock_relabelFrom_iff,
    ne_eq]

/-- A read or write contributes itself. -/
private theorem ops_cons_op (o : Op n X) (s : List (Action n X)) :
    ops (.op o :: s) = o :: ops s := rfl

/-- Lock requests contribute no reads or writes. -/
private theorem ops_cons_lock (t : Fin n) (x : X) (m : LockMode) (s : List (Action n X)) :
    ops (.lock t x m :: s) = ops s := rfl

/-- Releases contribute no reads or writes. -/
private theorem ops_cons_unlock (t : Fin n) (x : X) (s : List (Action n X)) :
    ops (.unlock t x :: s) = ops s := rfl

/-- Reads and writes of a relabeling from counters. -/
private theorem ops_relabelFrom (c : Fin n → ℕ) (s : List (Action n X)) :
    ops (relabelFrom c s) = labelFrom c ((ops s).map Op.erase) := by
  induction s generalizing c with
  | nil => simp [relabelFrom, ops, labelFrom]
  | cons a s ih =>
    cases a with
    | op o =>
      have herase : (o.erase).txn = o.txn := rfl
      simp only [relabelFrom, ops_cons_op, List.map_cons, labelFrom, herase, ih]
    | lock t x m => simp only [relabelFrom, ops_cons_lock, ih]
    | unlock t x => simp only [relabelFrom, ops_cons_unlock, ih]

/-- **Relabeling changes only identifiers.** With identifiers forgotten, the relabeling of `s`
equals `s` position by position. -/
theorem map_forgetStep_relabel (s : List (Action n X)) :
    (relabel s).map Action.forgetStep = s.map Action.forgetStep :=
  map_forgetStep_relabelFrom _ s

/-- **Reads and writes of the relabeling.** They are the occurrence labeling of the erased
reads and writes of `s`. -/
theorem ops_relabel (s : List (Action n X)) :
    ops (relabel s) = label ((ops s).map Op.erase) :=
  ops_relabelFrom _ s

/-- **The relabeling has distinct reads and writes**, for every locked schedule `s`. -/
theorem nodup_ops_relabel (s : List (Action n X)) : (ops (relabel s)).Nodup := by
  rw [ops_relabel]
  exact nodup_label _

/-- **Lock coverage holds for `relabel s` iff it holds for `s`.** -/
theorem locksCover_relabel_iff (s : List (Action n X)) :
    LocksCover (relabel s) ↔ LocksCover s := by
  constructor
  · intro hwf p o' hpos'
    obtain ⟨o, hpos, htxn, hacc, hitem⟩ := exists_op_of_getElem?_relabelFrom' hpos'
    have h := hwf p o hpos
    have h2 : HoldsBefore s o.txn o.item (o.access.mode) p :=
      holdsBefore_relabelFrom_iff.mp h
    rw [htxn, hitem, hacc] at h2
    exact h2
  · intro hwf p o hpos
    obtain ⟨o', hpos', htxn, hacc, hitem⟩ := exists_op_of_getElem?_relabelFrom hpos
    have h := hwf p o' hpos'
    have h2 : HoldsBefore (relabel s) o'.txn o'.item (o'.access.mode) p :=
      holdsBefore_relabelFrom_iff.mpr h
    rw [htxn, hitem, hacc] at h2
    exact h2

/-- **Legality holds for `relabel s` iff it holds for `s`.** -/
theorem legal_relabel_iff (s : List (Action n X)) : Legal (relabel s) ↔ Legal s := by
  simp only [Legal, LegalAt]
  have hlen : (relabel s).length = s.length := length_relabelFrom _ s
  constructor
  · intro h p hp x t t' m m' htt' ht ht'
    have hp' : p ≤ (relabel s).length := by rw [hlen]; exact hp
    have ht1 : HoldsBefore (relabel s) t x m p := holdsBefore_relabelFrom_iff.mpr ht
    have ht2 : HoldsBefore (relabel s) t' x m' p := holdsBefore_relabelFrom_iff.mpr ht'
    exact h p hp' x t t' m m' htt' ht1 ht2
  · intro h p hp x t t' m m' htt' ht ht'
    have hp' : p ≤ s.length := by rw [← hlen]; exact hp
    have ht1 : HoldsBefore s t x m p := holdsBefore_relabelFrom_iff.mp ht
    have ht2 : HoldsBefore s t' x m' p := holdsBefore_relabelFrom_iff.mp ht'
    exact h p hp' x t t' m m' htt' ht1 ht2

/-- **The two-phase property holds for `relabel s` iff it holds for `s`.** -/
theorem twoPhase_relabel_iff (s : List (Action n X)) : TwoPhase (relabel s) ↔ TwoPhase s := by
  simp only [TwoPhase]
  constructor
  · intro h t p q x y m hp hq
    have hp' : (relabel s)[p]? = some (.unlock t x) :=
      getElem?_unlock_relabelFrom_iff.mpr hp
    have hq' : (relabel s)[q]? = some (.lock t y m) :=
      getElem?_lock_relabelFrom_iff.mpr hq
    exact h t p q x y m hp' hq'
  · intro h t p q x y m hp hq
    have hp' : s[p]? = some (.unlock t x) := getElem?_unlock_relabelFrom_iff.mp hp
    have hq' : s[q]? = some (.lock t y m) := getElem?_lock_relabelFrom_iff.mp hq
    exact h t p q x y m hp' hq'

/-- **The strict two-phase property holds for `relabel s` iff it holds for `s`.** -/
theorem strictTwoPhase_relabel_iff (s : List (Action n X)) :
    StrictTwoPhase (relabel s) ↔ StrictTwoPhase s := by
  simp only [StrictTwoPhase]
  constructor
  · intro h
    obtain ⟨h2, hst⟩ := h
    refine ⟨(twoPhase_relabel_iff s).mp h2, ?_⟩
    intro t x p hp hx q o hq ho
    have hp' : (relabel s)[p]? = some (.unlock t x) :=
      getElem?_unlock_relabelFrom_iff.mpr hp
    have hx' : HoldsBefore (relabel s) t x .exclusive p :=
      holdsBefore_relabelFrom_iff.mpr hx
    obtain ⟨o', hq', hotxn, -, -⟩ := exists_op_of_getElem?_relabelFrom' hq
    have ho' : o'.txn = t := hotxn.trans ho
    exact hst t x p hp' hx' q o' hq' ho'
  · intro h
    obtain ⟨h2, hst⟩ := h
    refine ⟨(twoPhase_relabel_iff s).mpr h2, ?_⟩
    intro t x p hp hx q o hq ho
    have hp' : s[p]? = some (.unlock t x) := getElem?_unlock_relabelFrom_iff.mp hp
    have hx' : HoldsBefore s t x .exclusive p := holdsBefore_relabelFrom_iff.mp hx
    obtain ⟨o', hq', hotxn, -, -⟩ := exists_op_of_getElem?_relabelFrom hq
    have ho' : o'.txn = t := hotxn.trans ho
    exact hst t x p hp' hx' q o' hq' ho'

/-! ### Serializability of histories -/

/-- **Swap-serializable history.** Some serial history is reachable from `h` by zero or more
exchanges of adjacent operations of different transactions that do not conflict. -/
def SwapSerializable (h : List (RawOp n X)) : Prop := ∃ h', SwapEquiv h h' ∧ IsSerialHistory h'

/-- **Swap serializability is conflict serializability of the labeling.** A history is
swap-serializable exactly when its occurrence labeling is conflict-serializable. -/
theorem swapSerializable_iff_conflictSerializable_label (h : List (RawOp n X)) :
    SwapSerializable h ↔ ConflictSerializable (label h) := by
  constructor
  · rintro ⟨h', hss, hser⟩
    refine ⟨label h', (isSerial_label_iff h').mpr hser, ?_⟩
    have hpath := swapEquiv_iff_reflTransGen_label.mp hss
    exact (conflictEquiv_iff_reflTransGen_adjSwap (nodup_label h)).mpr hpath
  · rintro ⟨s', hser, hce⟩
    have hpath := (conflictEquiv_iff_reflTransGen_adjSwap (nodup_label h)).mp hce
    obtain ⟨h'', rfl, hss⟩ := exists_swap_of_reflTransGen_label hpath
    exact ⟨h'', hss, (isSerial_label_iff h'').mp hser⟩

/-- **Precedence graph of the labeling.** It has an edge from `i` to `j` exactly when the history
`h` has a precedence edge from `i` to `j`. -/
theorem edge_precedenceGraph_label_iff [DecidableEq X] (h : List (RawOp n X)) (i j : Fin n) :
    (precedenceGraph (label h)).Edge i j ↔ HistoryPrecedenceEdge h i j := by
  rw [edge_precedenceGraph]
  exact precedenceEdge_label_iff h i j

/-- **Serializability theorem for histories.** A history, possibly with repeated values, is
swap-serializable exactly when the precedence graph of its occurrence labeling is acyclic. -/
theorem swapSerializable_iff_isAcyclic [DecidableEq X] (h : List (RawOp n X)) :
    SwapSerializable h ↔ TopologicalSort.IsAcyclic (precedenceGraph (label h)) := by
  rw [swapSerializable_iff_conflictSerializable_label,
    conflictSerializable_iff_isAcyclic (nodup_label h)]

/-- **Serial witness.** If `order` is a topological order of the precedence graph of the
labeling of `h` (for instance one computed by `TopologicalSort.sort`), then stably sorting the
labeling by the position of each transaction in `order` and erasing the identifiers gives a
serial history reachable from `h` by swaps. -/
theorem isSerialHistory_and_swapEquiv_serialize [DecidableEq X] {h : List (RawOp n X)}
    {order : List (Fin n)}
    (horder : TopologicalSort.IsTopologicalOrder (precedenceGraph (label h)) order) :
    IsSerialHistory ((serialize order (label h)).map Op.erase) ∧
      SwapEquiv h ((serialize order (label h)).map Op.erase) := by
  have hce := conflictEquiv_serialize (nodup_label h) horder
  have hpath := (conflictEquiv_iff_reflTransGen_adjSwap (nodup_label h)).mp hce
  obtain ⟨h'', hs', hss⟩ := exists_swap_of_reflTransGen_label hpath
  have hser : IsSerial (serialize order (label h)) :=
    isSerial_serialize (label h) (fun i => (horder.2.1 i).mpr (List.mem_finRange i))
  rw [hs'] at hser ⊢
  rw [map_erase_label]
  exact ⟨(isSerial_label_iff h'').mp hser, hss⟩

/-- **Two-phase locking theorem for histories.** If a locked schedule is covered by locks, legal
and two-phase, its erased reads and writes form a swap-serializable history. No hypothesis on
repeated operations is needed. -/
theorem TwoPhase.swapSerializable_map_erase_ops {s : List (Action n X)} (hwf : LocksCover s)
    (hl : Legal s) (h2 : TwoPhase s) : SwapSerializable ((ops s).map Op.erase) := by
  have hcs := TwoPhase.conflictSerializable (nodup_ops_relabel s)
    ((locksCover_relabel_iff s).mpr hwf) ((legal_relabel_iff s).mpr hl)
    ((twoPhase_relabel_iff s).mpr h2)
  rw [ops_relabel] at hcs
  exact (swapSerializable_iff_conflictSerializable_label _).mpr hcs

/-- **Strict two-phase locking theorem for histories.** If a locked schedule is covered by
locks, legal and strict two-phase (exclusive locks released only after the transaction's last
read or write; there are no commit or abort actions), its erased reads and writes form a
swap-serializable history, with no hypothesis on repeated operations. -/
theorem StrictTwoPhase.swapSerializable_map_erase_ops {s : List (Action n X)}
    (hwf : LocksCover s) (hl : Legal s) (h : StrictTwoPhase s) :
    SwapSerializable ((ops s).map Op.erase) := by
  have hcs := StrictTwoPhase.conflictSerializable (nodup_ops_relabel s)
    ((locksCover_relabel_iff s).mpr hwf) ((legal_relabel_iff s).mpr hl)
    ((strictTwoPhase_relabel_iff s).mpr h)
  rw [ops_relabel] at hcs
  exact (swapSerializable_iff_conflictSerializable_label _).mpr hcs

end Cslib.Databases
