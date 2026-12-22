/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Peeling known erasures in a simple Tanner system

Sources:
* C. Di, D. Proietti, I. E. Telatar, T. J. Richardson and R. L. Urbanke, *Finite-length analysis of
  low-density parity-check codes on the binary erasure channel*, IEEE Trans. Inform. Theory 48(6)
  (2002), pp. 1570–1579, Definition 1.1, p. 1571 and Lemma 1.1, pp. 1571–1572 (not read;
  unverified): stopping sets, the unique maximal stopping set and the residual of erasure peeling.
* Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.5(2)–(3), pp. 161–162;
  §4.5, Problem 4.10(1), p. 126: unique-neighbor counts. The exercises ask for expansion
  consequences and a bit-flip decoder against errors. -/

@[expose] public section

namespace InformationTheory.TannerPeeling

open Finset
variable {V : Type*} [DecidableEq V]

/-- **Residual set with no check of degree one.**
A mask is stopping when each check meets it in zero or at least two positions. This
includes the empty mask; no regularity of the check list is required.

Sources: C. Di, D. Proietti, I. E. Telatar, T. J. Richardson and R. L. Urbanke, *Finite-length
analysis of low-density parity-check codes on the binary erasure channel*, IEEE Trans. Inform.
Theory 48(6) (2002), pp. 1570–1579, Definition 1.1, p. 1571 (not read; unverified), for rows without
repeated incidences.
Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.5, Problem 4.10(1), p. 126,
defines a unique edge neighbor. -/
def Stopping (H : List (Finset V)) (E : Finset V) : Prop := ∀ r ∈ H, (r ∩ E).card ≠ 1

instance (H : List (Finset V)) (E : Finset V) : Decidable (Stopping H E) := by
  unfold Stopping; infer_instance

/-- **All positions solvable before a round.**
Among the erased positions keep each $v$ for which a check has precisely $v$ missing.
This is computed from the mask alone and does not read erased data.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.5(2)–(3), pp. 161–162; this singleton erasure rule differs from the exercise's rule for flipping erroneous bits. -/
def ready (H : List (Finset V)) (E : Finset V) := E.filter fun v ↦ ∃ r ∈ H, r ∩ E = {v}

private lemma inside {r E : Finset V} {v : V} (h : r ∩ E = {v}) : v ∈ r ∧ v ∈ E :=
  mem_inter.mp (h ▸ mem_singleton_self v)
private lemma stable (H : List (Finset V)) (E : Finset V) : Stopping H E ↔ ready H E = ∅ := by
  rw [ready, filter_eq_empty_iff]; constructor
  · rintro stop v _ ⟨r, hr, eq⟩; exact stop r hr (eq ▸ card_singleton _)
  · intro h r hr one; obtain ⟨v, eq⟩ := card_eq_one.mp one; exact h (inside eq).2 ⟨r, hr, eq⟩

/-- **Greatest stopping subset of a given mask.**
Take the union of the stopping subsets contained in the input mask. See `terminal`.

Source: C. Di, D. Proietti, I. E. Telatar, T. J. Richardson and R. L. Urbanke, *Finite-length
analysis of low-density parity-check codes on the binary erasure channel*, IEEE Trans. Inform.
Theory 48(6) (2002), pp. 1570–1579, Definition 1.1, p. 1571 (not read; unverified). -/
def core (H : List (Finset V)) (E : Finset V) := (E.powerset.filter (Stopping H)).biUnion id

private lemma contains {H : List (Finset V)} {E S : Finset V} (hs : S ⊆ E) (h : Stopping H S) :
    S ⊆ core H E := fun _ hv ↦ mem_biUnion.mpr ⟨S, mem_filter.mpr ⟨mem_powerset.mpr hs, h⟩, hv⟩
private lemma safe {H : List (Finset V)} {S E : Finset V} (hs : S ⊆ E) (h : Stopping H S) :
    Disjoint S (ready H E) := by
  apply disjoint_left.mpr; intro v hv hready
  obtain ⟨r, hr, eq⟩ := (mem_filter.mp hready).2
  apply h r hr; rw [card_eq_one]; refine ⟨v, eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
  · exact mem_inter.mpr ⟨(inside eq).1, hv⟩
  · intro w hw; apply mem_singleton.mp; rw [← eq]
    exact mem_inter.mpr ⟨(mem_inter.mp hw).1, hs (mem_inter.mp hw).2⟩

/-- **Greatest-core characterization and one-round invariance.**
The core is stopping, lies in the original erasures and contains every stopping subset
there. Deleting *any* subset of the currently solvable positions leaves the core unchanged.
Thus a later choice of order cannot destroy a surviving stopping set.

Source: C. Di, D. Proietti, I. E. Telatar, T. J. Richardson and R. L. Urbanke, *Finite-length
analysis of low-density parity-check codes on the binary erasure channel*, IEEE Trans. Inform.
Theory 48(6) (2002), pp. 1570–1579, Definition 1.1, p. 1571 (not read; unverified), for the first
three conjuncts, and the proof of Lemma 1.1, pp. 1571–1572 (not read; unverified), for the
fourth. -/
theorem greatest (H : List (Finset V)) (E : Finset V) :
    core H E ⊆ E ∧ Stopping H (core H E) ∧ (∀ S ⊆ E, Stopping H S → S ⊆ core H E) ∧
    ∀ B ⊆ ready H E, core H (E \ B) = core H E := by
  have sub (T : Finset V) : core H T ⊆ T := by
    intro v hv; obtain ⟨S, hS, hv⟩ := mem_biUnion.mp hv
    exact (mem_powerset.mp (mem_filter.mp hS).1) hv
  have stop (T : Finset V) : Stopping H (core H T) := by
    rw [stable, ← subset_empty]; intro v hv
    obtain ⟨S, hS, hin⟩ := mem_biUnion.mp (mem_filter.mp hv).1
    obtain ⟨subS, stopS⟩ := mem_filter.mp hS
    exact (disjoint_left.mp (safe (contains (mem_powerset.mp subS) stopS) stopS) hin hv).elim
  refine ⟨sub E, stop E, fun _ hs h ↦ contains hs h, fun B hB ↦ subset_antisymm ?_ ?_⟩
  · exact contains ((sub _).trans sdiff_subset) (stop _)
  · apply contains _ (stop _); intro v hv; exact mem_sdiff.mpr ⟨sub _ hv,
      fun hb ↦ disjoint_left.mp (safe (sub E) (stop E)) hv (hB hb)⟩

/-- **Binary Tanner equations.**
A complete word is valid when its binary sum vanishes on every listed check. Neighborhoods
are sets of distinct positions, so repeated incidences inside a check are not modeled.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.5, pp. 161–162; this is its binary parity condition restricted to simple incidence rows. -/
def Valid (H : List (Finset V)) (x : V → ZMod 2) := ∀ r ∈ H, ∑ v ∈ r, x v = 0

/-- **Recover a bit using the first witnessing check.**
If a row meets the erasures in just $v$, return the negative sum of its other entries
(which equals their XOR in the binary field). If no such check exists, return the old
placeholder. The old value at $v$ is not used in the success branch.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.5(2)–(3), pp. 161–162; this recovers a known erasure from one parity check, not a corrupted bit by voting. -/
def recover (H : List (Finset V)) (E : Finset V) (y : V → ZMod 2) (v : V) : ZMod 2 :=
  match H.find? (fun r ↦ decide (r ∩ E = {v})) with
  | none => y v
  | some r => -(∑ w ∈ r.erase v, y w)

/-- **A singleton check reconstructs the true erased value.**
Assume a complete codeword agrees with the partial input everywhere outside $E$. At every
ready position recovery from the old partial state gives the codeword bit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.5(2)–(3), pp. 161–162; the all-codeword correctness claim for singleton erasures is derived here. -/
theorem recover_eq {H : List (Finset V)} {E : Finset V} {x y : V → ZMod 2} (hx : Valid H x)
    (hy : ∀ w ∉ E, y w = x w) {v : V} (hv : v ∈ ready H E) : recover H E y v = x v := by
  unfold recover; cases eq : H.find? (fun r ↦ decide (r ∩ E = {v})) with
  | none =>
    obtain ⟨r, hr, hs⟩ := (mem_filter.mp hv).2
    have no := List.find?_eq_none.mp eq r hr; simp [hs] at no
  | some r =>
    have h : r ∩ E = {v} :=
      of_decide_eq_true (List.find?_some (p := fun r ↦ decide (r ∩ E = {v})) eq)
    have sum : (∑ w ∈ r.erase v, y w) = ∑ w ∈ r.erase v, x w := by
      apply sum_congr rfl; intro w hw; apply hy; intro he
      have mem := mem_inter.mpr ⟨(mem_erase.mp hw).2, he⟩
      exact (mem_erase.mp hw).1 (mem_singleton.mp (h ▸ mem))
    change -(∑ w ∈ r.erase v, y w) = x v
    rw [sum, neg_eq_iff_add_eq_zero]
    exact (sum_erase_add _ _ (inside h).1).trans (hx _ (List.mem_of_find?_eq_some eq))

/-- **Admissible scheduling rule.**
At each clock value choose only positions currently ready, and choose at least one if any
are ready. The rule may depend on both the residual mask and the clock. Arbitrary serial
orders as well as simultaneous batches are allowed; indefinite stalling is not.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.5(3), pp. 161–162;
the hint updates several erroneous bits. This scheduling contract concerns singleton erasures
only. -/
def Legal (H : List (Finset V)) (pick : ℕ → Finset V → Finset V) : Prop :=
  ∀ k E, pick k E ⊆ ready H E ∧ (ready H E ≠ ∅ → pick k E ≠ ∅)

/-- **Run scheduled parity recovery.**
Return the residual erasures, the filled word and the count of productive rounds. During
a batch all repairs use the same pre-round mask and word. Fuel bounds execution; the
correctness result below needs no more fuel than the original number of erasures.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.5(2)–(3), pp. 161–162;
this is a deterministic erasure implementation for supplied rows and a schedule, not the book's
adversarial bit-flip decoder. -/
def peel (H : List (Finset V)) (pick : ℕ → Finset V → Finset V) :
    ℕ → Finset V → (V → ZMod 2) → Finset V × (V → ZMod 2) × ℕ
  | 0, E, y => (E, y, 0)
  | k + 1, E, y => let B := pick k E
                 if B = ∅ then (E, y, 0) else
                   let r := peel H pick k (E \ B) (fun v ↦ if v ∈ B then recover H E y v else y v)
                   (r.1, r.2.1, r.2.2 + 1)

private lemma fixed {H : List (Finset V)} {E : Finset V} (hs : Stopping H E) : core H E = E :=
  subset_antisymm (greatest H E).1 (contains (Subset.rfl) hs)

/-- **Order-independent termination, progress and recovered bits.**
Let the fuel be at least the size of the initial mask. Every legal schedule returns exactly
its greatest stopping subset. Each productive round charges at least one erased coordinate,
so rounds plus residual size never exceed the initial size. For every compatible complete
codeword, all returned values outside the residual are its actual bits.

Source: C. Di, D. Proietti, I. E. Telatar, T. J. Richardson and R. L. Urbanke, *Finite-length
analysis of low-density parity-check codes on the binary erasure channel*, IEEE Trans. Inform.
Theory 48(6) (2002), pp. 1570–1579, Lemma 1.1, pp. 1571–1572 (not read; unverified), for the
residual being the greatest stopping subset. The fuel and round-count bound, the schedule contract
and the correctness of the filled bits are derived here. -/
theorem terminal (H : List (Finset V)) (pick : ℕ → Finset V → Finset V) (ok : Legal H pick)
    (k : ℕ) (E : Finset V) (y : V → ZMod 2) (fuel : E.card ≤ k) :
    let ans := peel H pick k E y
    ans.1 = core H E ∧ ans.2.2 + ans.1.card ≤ E.card ∧ ∀ x, Valid H x →
      (∀ v ∉ E, y v = x v) → ∀ v ∉ ans.1, ans.2.1 v = x v := by
  induction k generalizing E y with
  | zero =>
    have he : E = ∅ := card_eq_zero.mp (by omega)
    have stop : Stopping H E := by subst E; intro r _; simp
    exact ⟨(fixed stop).symm, by simp [peel], fun _ _ hy ↦ hy⟩
  | succ k ih =>
    let B := pick k E; have sub : B ⊆ ready H E := (ok k E).1
    by_cases h : B = ∅
    · have stop := (stable H E).mpr (by_contra fun hn ↦ (ok k E).2 hn h)
      simpa only [peel, show pick k E = ∅ from h, ite_true, zero_add] using
        (show E = core H E ∧ E.card ≤ E.card ∧ ∀ x, Valid H x → (∀ v ∉ E, y v = x v) →
          ∀ v ∉ E, y v = x v from ⟨(fixed stop).symm, le_rfl, fun _ _ hy ↦ hy⟩)
    · let new v := if v ∈ B then recover H E y v else y v
      have hsub : B ⊆ E := sub.trans (filter_subset ..)
      have lt : (E \ B).card < E.card := by
        rw [card_sdiff_of_subset hsub]; have := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
        have := card_le_card hsub; omega
      obtain ⟨eq, cost, corr⟩ := ih (E \ B) new (by omega)
      simp only [peel, show pick k E ≠ ∅ from h, ite_false]
      let r := peel H pick k (E \ B) new
      refine ⟨eq.trans ((greatest H E).2.2.2 B sub), ?_, ?_⟩
      · change r.2.2 + 1 + r.1.card ≤ E.card; change r.2.2 + r.1.card ≤ _ at cost; omega
      intro x hx hy; apply corr x hx; intro v hv; dsimp [new]; split_ifs with hb
      · exact recover_eq hx hy (sub hb)
      · exact hy v (fun he ↦ hv (mem_sdiff.mpr ⟨he, hb⟩))

/-- **Exact criterion for complete erasure recovery.**
An exhausted legal peeling run succeeds iff the initial erasures contain no nonempty
stopping subset. See `terminal` and `confluence`.

Source: C. Di, D. Proietti, I. E. Telatar, T. J. Richardson and R. L. Urbanke, *Finite-length
analysis of low-density parity-check codes on the binary erasure channel*, IEEE Trans. Inform.
Theory 48(6) (2002), pp. 1570–1579, Lemma 1.1, pp. 1571–1572 (not read; unverified). -/
theorem succeeds (H : List (Finset V)) (pick : ℕ → Finset V → Finset V) (ok : Legal H pick)
    (E : Finset V) (y : V → ZMod 2) : (peel H pick E.card E y).1 = ∅ ↔
      ∀ S ⊆ E, Stopping H S → S = ∅ := by
  rw [(terminal H pick ok _ E y le_rfl).1]; constructor
  · intro h S hs hS; exact subset_empty.mp (h ▸ contains hs hS)
  · intro h; exact h _ (greatest H E).1 (greatest H E).2.1

/-- **Sequential and parallel schedules.**
Order the finite mask by any linear order on positions. Taking its least ready position
(or none if blocked) is a legal single-step schedule. Taking every ready position is a
legal parallel schedule. The theorem `terminal` therefore applies to both.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.5(3), pp. 161–162; these two erasure schedules are compared here, not asserted by the source's bit-flip hint. -/
theorem schedules {U : Type*} [LinearOrder U] (H : List (Finset U)) :
    Legal H (fun _ E ↦ ready H E) ∧
    Legal H (fun _ E ↦ if h : (ready H E).Nonempty then {(ready H E).min' h} else ∅) := by
  refine ⟨fun _ _ ↦ ⟨Subset.rfl, id⟩, fun _ E ↦ ?_⟩
  dsimp only; split_ifs with h
  · exact ⟨singleton_subset_iff.mpr (min'_mem _ h), fun _ ↦ singleton_ne_empty _⟩
  · simp [not_nonempty_iff_eq_empty.mp h]

/-- **Reordering checks and changing schedules preserve the terminal mask.**
Two check lists with the same neighborhoods may be peeled with different legal schedules
and unrelated placeholder bits. Their final erasure masks coincide. No compatible codeword
is required for this purely combinatorial equality.

Source: C. Di, D. Proietti, I. E. Telatar, T. J. Richardson and R. L. Urbanke, *Finite-length
analysis of low-density parity-check codes on the binary erasure channel*, IEEE Trans. Inform.
Theory 48(6) (2002), pp. 1570–1579, Lemma 1.1, pp. 1571–1572 (not read; unverified). -/
theorem confluence (H G : List (Finset V)) (rows : ∀ r, r ∈ H ↔ r ∈ G)
    (f g : ℕ → Finset V → Finset V) (hf : Legal H f) (hg : Legal G g) (E : Finset V)
    (y z : V → ZMod 2) : (peel H f E.card E y).1 = (peel G g E.card E z).1 := by
  rw [(terminal H f hf _ E y le_rfl).1, (terminal G g hg _ E z le_rfl).1]
  have eq (S : Finset V) : Stopping H S ↔ Stopping G S := by simp only [Stopping, rows]
  simp only [core, eq]

/-- **Unique-neighbor expansion implies small-mask recovery.**
Suppose every nonempty set of at most $K$ positions has a check meeting it exactly once.
Then any legal schedule recovers all erasures of size at most $K$, for every compatible
codeword and every initialization of the missing bits.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.5, Problem 4.10(1), p. 126
and §5.5, Problem 5.5(2)–(3), pp. 161–162; this applies the positive unique-neighbor property to
known erasures, rather than invoking an adversarial bit-flip guarantee. -/
theorem small_masks (H : List (Finset V)) (K : ℕ) (expands : ∀ S : Finset V,
    S.Nonempty → S.card ≤ K → ∃ r ∈ H, (r ∩ S).card = 1) (E : Finset V) (size : E.card ≤ K)
    (pick : ℕ → Finset V → Finset V) (ok : Legal H pick) (x y : V → ZMod 2) (hx : Valid H x)
    (hy : ∀ v ∉ E, y v = x v) : let ans := peel H pick E.card E y
    ans.1 = ∅ ∧ ans.2.1 = x := by
  intro ans; have empty : ans.1 = ∅ := (succeeds H pick ok E y).mpr (by
    intro S hs stop; by_contra hn
    obtain ⟨r, hr, eq⟩ := expands S (nonempty_iff_ne_empty.mpr hn) ((card_le_card hs).trans size)
    exact stop r hr eq)
  refine ⟨empty, funext fun v ↦ (terminal H pick ok _ E y le_rfl).2.2 x hx hy v ?_⟩
  change v ∉ ans.1; simp [empty]

/-- **Counting certificate for a unique neighboring check.**
Across all checks let $T$ count those touching $S$, $U$ those touching it once, and $e$
the total incidences with $S$. Then $2T\le e+U$, so $2T>e$ guarantees a singleton.
No regularity is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.5, Problem 4.10(1), p. 126;
the source asks for the unique-edge-neighbor lower bound from expansion. This is its elementary
incidence count in the simple-row model. -/
theorem neighbor_count (H : List (Finset V)) (S : Finset V) :
    let d := fun r : Finset V ↦ (r ∩ S).card
    let t := H.countP (fun r ↦ decide (0 < d r)); let u := H.countP (fun r ↦ decide (d r = 1))
    let e := (H.map d).sum
    2 * t ≤ e + u ∧ (e < 2 * t → ∃ r ∈ H, d r = 1) := by
  intro d t u e
  have count (L : List (Finset V)) : 2 * L.countP (fun r ↦ decide (0 < d r)) ≤
      (L.map d).sum + L.countP (fun r ↦ decide (d r = 1)) := by
    induction L with
    | nil => simp
    | cons r L ih => simp only [List.countP_cons, List.map_cons, List.sum_cons, decide_eq_true_eq]
                     split_ifs <;> omega
  refine ⟨count H, fun h ↦ ?_⟩
  have pos : 0 < u := by have : 2 * t ≤ e + u := count H; omega
  simpa [u] using List.countP_pos_iff.mp pos

/-- **Strict half-degree vertex expansion supplies singleton checks.**
Suppose each position of a nonempty set $S$ occurs in exactly $D$ check rows, and the
number of touched checks exceeds $D|S|/2$. Then some row meets $S$ just once. Applied to
each small set this discharges the hypothesis of `small_masks` using only incidence counts.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.5, Problem 4.10(1), p. 126
and §5.5, Problem 5.5(2), p. 161; this derives singleton existence from strict expansion in the
simple-row convention, to be used for erasure recovery here. -/
theorem regular_unique (H : List (Finset V)) (S : Finset V) (D : ℕ)
    (reg : ∀ v ∈ S, H.countP (fun r ↦ decide (v ∈ r)) = D)
    (expand : D * S.card < 2 * H.countP (fun r ↦ decide (0 < (r ∩ S).card))) :
    ∃ r ∈ H, (r ∩ S).card = 1 := by
  have degree (L : List (Finset V)) : (L.map (fun r ↦ (r ∩ S).card)).sum =
      ∑ v ∈ S, L.countP (fun r ↦ decide (v ∈ r)) := by
    induction L with
    | nil => simp
    | cons r L ih =>
      have eq : S.filter (· ∈ r) = r ∩ S := by ext; simp [and_comm]
      simp only [List.map_cons, List.sum_cons, List.countP_cons, decide_eq_true_eq, ih,
        sum_add_distrib, sum_boole, Nat.cast_id, eq]; omega
  apply (neighbor_count H S).2; rw [degree, sum_eq_card_nsmul reg, nsmul_eq_mul, Nat.mul_comm]
  exact expand

omit [DecidableEq V] in
/-- **Test for unique completion by the full parity system.**
At any erasure mask $E$, different valid words can agree on all known positions exactly
when there is a nonzero valid word supported in $E$. Equivalently, after erasing $E$, the
restricted homogeneous check system has trivial kernel iff all compatible completions are
unique. This algebraic test does not require the mask to have a singleton check.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.5, pp. 161–162;
the source gives binary parity equations. The completion criterion: C. Di, D. Proietti,
I. E. Telatar, T. J. Richardson and R. L. Urbanke, *Finite-length analysis of low-density
parity-check codes on the binary erasure channel*, IEEE Trans. Inform. Theory 48(6) (2002),
Section III-A, proof of Theorem 3.1, p. 1576 (not read; unverified). -/
theorem unique_completion (H : List (Finset V)) (E : Finset V) :
    (∀ x y, Valid H x → Valid H y → (∀ v ∉ E, x v = y v) → x = y) ↔
      ∀ z, Valid H z → (∀ v ∉ E, z v = 0) → z = 0 := by
  constructor
  · intro h z hz he; exact h z 0 hz (by intro r _; simp) he
  · intro h x y hx hy he
    apply sub_eq_zero.mp; apply h
    · intro r hr; simp only [Pi.sub_apply, sum_sub_distrib, hx r hr, hy r hr, sub_self]
    · intro v hv; simp [he v hv]

/-- **Peeling preserves the entire space of erasure ambiguities.**
A homogeneous codeword vanishing outside the original erasures vanishes outside their
stopping core as well, and conversely.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.5(2)–(3), pp. 161–162;
this compares singleton erasure recovery with identifiability from all parity equations. The
exercise itself asks about unknown errors. -/
theorem residual_kernel (H : List (Finset V)) (E : Finset V) (z : V → ZMod 2) (hz : Valid H z) :
    (∀ v ∉ E, z v = 0) ↔ ∀ v ∉ core H E, z v = 0 := by
  constructor
  · intro h v hv
    have ok : Legal H (fun _ T ↦ ready H T) := fun _ _ ↦ ⟨Subset.rfl, id⟩
    obtain ⟨eq, _, val⟩ := terminal H _ ok E.card E (fun _ ↦ 0) le_rfl
    have out := eq.symm ▸ hv
    have a := val z hz (fun i hi ↦ (h i hi).symm) v out
    have b := val 0 (by intro r _; simp) (fun _ _ ↦ rfl) v out
    exact a.symm.trans b
  · exact fun h v hv ↦ h v (fun hc ↦ hv ((greatest H E).1 hc))

end InformationTheory.TannerPeeling
