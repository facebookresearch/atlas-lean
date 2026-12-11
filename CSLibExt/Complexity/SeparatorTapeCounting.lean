/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-!
# Counting common tapes by passing separator messages along an interval path

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.2, Proposition 3.5, p. 53. Vadhan uses a union bound over inputs to guarantee a common tape at
sufficiently low per-input error. Exact counting and reconstruction here exploit a prescribed
window structure and do not require the union bound to succeed.
-/

@[expose] public section
open Finset

namespace SeparatorTapeCounting

variable {w n : ℕ}
local notation "Bits" n => Fin n → Bool
local notation "Bag" w => (Fin (w + 1) → Bool) → Bool

/-- **Check original tape positions.** At offset `j`, predicate `P` receives the bits at
`j,...,j+w`, then advance by one. With `m` constraints starting at zero, this uses only
positions below `w+m`. Predicates on smaller subintervals can ignore unused inputs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.2, Proposition 3.5, p. 53, concerns one common tape. Consecutive windows of predicates are the
additional structural assumption used here. -/
def checks (x : ℕ → Bool) : List (Bag w) → ℕ → Bool
  | [], _ => true
  | P :: ps, j => P (fun i => x (j + i.val)) && checks x ps (j + 1)

/-- **Running intersection.** A variable at position `v` occurs in the bag starting at `i`
precisely when `i≤v≤i+w`. If it occurs at two starts then it occurs at every intermediate
start. Once past a bag's leftmost position, that position will never re-enter.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.2, Proposition 3.5, p. 53. The interval property used to count without inconsistent reused
tape bits is proved here, not assumed by the proposition. -/
theorem consecutive {v i j k w : ℕ} (h : i ≤ j) (h' : j ≤ k) (hi : i ≤ v ∧ v ≤ i + w)
    (hk : k ≤ v ∧ v ≤ k + w) : j ≤ v ∧ v ≤ j + w := by omega

/-- **Next separator state.** Append the single fresh bit on the right of the current `w`
separator bits and forget the oldest bit. At `w=0` there is just one separator state.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.2, Proposition 3.5, p. 53. The message state and shift are local. -/
def shift (q : Bits w) (b : Bool) : Bits w := fun j => (Fin.snoc q b : Fin (w + 1) → Bool) j.succ

/-- **Direct evaluation on a separator and fresh bits.** One fresh bit is consumed per bag.
The other inputs of the next predicate come from the shared separator, not another independent
tape. This semantics is related below to checking a single tape at its original indices.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.2, Proposition 3.5, p. 53. This sequential finite semantics for interval constraints is
supplied here. -/
def valid : (ps : List (Bag w)) → (Bits w) → (Fin ps.length → Bool) → Bool
  | [], _, _ => true
  | p :: ps, q, r => p (Fin.snoc q (r 0)) && valid ps (shift q (r 0)) (Fin.tail r)

/-- **Shared-variable consistency.** Given arbitrary original bits `x` and offset `j`, use its
first `w` bits from `j` as the separator and the following `ps.length` bits as fresh choices.
Sequential evaluation then equals the conjunction of the predicates at their original offsets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.2, p. 53. The correspondence between separator messages and actual tape variables is proved
here for this interval path. -/
theorem original (ps : List (Bag w)) (x : ℕ → Bool) (j : ℕ) :
    valid ps (fun i => x (j + i.val)) (fun t => x (j + w + t.val)) = checks x ps j := by
  induction ps generalizing j with
  | nil => rfl
  | cons p ps ih =>
    have eq : Fin.snoc (fun i : Fin w => x (j + i.val)) (x (j + w)) =
        fun i : Fin (w + 1) => x (j + i.val) := by
      funext i; induction i using Fin.lastCases <;> simp
    have old : shift (fun i : Fin w => x (j + i.val)) (x (j + w)) =
        fun i => x (j + 1 + i.val) := by
      funext i; unfold shift; rw [eq]
      exact congrArg x (show j + (i.val + 1) = j + 1 + i.val by omega)
    have fresh : Fin.tail (fun i : Fin (ps.length + 1) => x (j + w + i.val)) =
        fun i : Fin ps.length => x (j + 1 + w + i.val) := by
      funext i; exact congrArg x (show j + w + (i.val + 1) = j + 1 + w + i.val by omega)
    simp only [valid, checks, Fin.val_zero, Nat.add_zero, eq, old]
    exact congrArg (p (fun i => x (j + i.val)) && ·)
      ((congrArg (valid ps (fun i => x (j + 1 + i.val))) fresh).trans (ih _))


/-- **Cached separator messages and backpointers.** A finished tail has message one in each
state. A nonempty tail caches one `(count, first fresh bit)` cell per separator assignment and
keeps the child cache for reconstruction. The final all-one row is implicit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.2, Proposition 3.5, p. 53, proves existence by a union bound. These tables implement a
distinct exact search for the interval special case. -/
inductive Messages (w : ℕ) : ℕ → Type
  | done : Messages w 0
  | layer {m : ℕ} (cells : Vector (ℕ × Bool) (2 ^ w)) (tail : Messages w m) : Messages w (m + 1)

private def number (w : ℕ) : (Bits w) ≃ Fin (2 ^ w) :=
  ((Equiv.refl (Fin w)).arrowCongr finTwoEquiv.symm).trans finFunctionFinEquiv

/-- **Look up a message.** Read the count and preferred branch from the stored integer-indexed
cell of a separator word; in the implicit empty tail return the single empty continuation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.2, p. 53. This binary-addressed message access is defined here. -/
def Messages.get : {m : ℕ} → Messages w m → (Bits w) → ℕ × Bool
  | _, .done, _ => (1, false)
  | _, .layer cells _, q => cells[finFunctionFinEquiv (fun i => finTwoEquiv.symm (q i))]

/-- **Build the complete path cache.** Compute the child cache once. For each separator word,
sum the two allowed fresh-bit continuation counts and store whether the false branch is empty.
Each transition consults a stored tail value; it does not expand the descendant subtree anew.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.2, Proposition 3.5, p. 53. This counted search uses a given path of overlapping local
predicates, not a constructive bound for arbitrary tape constraints. -/
def build : (ps : List (Bag w)) → Messages w ps.length
  | [] => .done
  | p :: ps =>
    let tail := build ps
    let cells := Vector.ofFn fun j : Fin (2 ^ w) =>
      let q (i : Fin w) := finTwoEquiv (finFunctionFinEquiv.symm j i)
      let h (b : Bool) := if p (Fin.snoc q b) then (tail.get (shift q b)).1 else 0
      (h false + h true, decide (h false = 0))
    .layer cells tail

/-- **Separator update and cached branch.** For a given shared separator, test both values of
one fresh bit. Each allowed branch contributes the stored tail count at the shifted separator;
the preferred branch is false unless its contribution vanishes. The child count is not
multiplied by the number of ways of choosing bits already fixed in the separator.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.2, Proposition 3.5, p. 53. This local update is specific to the consecutive-bag model studied
here. -/
theorem step (p : Bag w) (ps : List (Bag w)) (q : Bits w) :
    let h (b : Bool) := if p (Fin.snoc q b) then ((build ps).get (shift q b)).1 else 0
    ((build (p :: ps)).get q) = (h false + h true, decide (h false = 0)) := by
  have he : (fun i => finTwoEquiv (finFunctionFinEquiv.symm (number w q) i)) = q :=
    (number w).symm_apply_apply q
  change (Vector.ofFn _)[(number w q).val] = _
  simp only [Vector.getElem_ofFn, Fin.eta, he]

private theorem split_count {k : ℕ} (F : (Fin (k + 1) → Bool) → Bool) :
    #{x | F x = true} = #{r | F (Fin.cons false r) = true} + #{r | F (Fin.cons true r) = true} := by
  let E := Fin.consEquiv fun _ : Fin (k + 1) => Bool
  simp only [card_filter]
  rw [← E.sum_comp (fun x => if F x then 1 else 0), Fintype.sum_prod_type, Fintype.sum_bool]
  exact Nat.add_comm ..

/-- **Message counts distinct completions.** Conditional on any fixed `w`-bit separator, its
stored count is exactly the number of fresh bit strings making all remaining bags pass. The
separator assignment is held once, including when the same bit occurs in many adjacent bags.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.2, Proposition 3.5, p. 53. This message invariant is an exact count from the local input
representation, not a product of independent bag probabilities. -/
theorem message_count (ps : List (Bag w)) (q : Bits w) :
    ((build ps).get q).1 = #{r | valid ps q r = true} := by
  induction ps generalizing q with
  | nil => simp [build, Messages.get, valid]
  | cons p ps ih =>
    refine Eq.trans ?_ (split_count (k := ps.length) (fun r => valid (p :: ps) q r)).symm
    rw [step]
    cases hf : p (Fin.snoc q false) <;> cases ht : p (Fin.snoc q true) <;>
      simp [valid, hf, ht, ih]

/-- **Follow a successful path.** Read the stored fresh-bit choice and shift the separator to
reconstruct one suffix. The count theorem below only guarantees a model from positive states.
No branching search or extra predicate evaluation is needed after the cache has been built.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.2, p. 53, motivates common tapes. The cached witness procedure is local. -/
def Messages.follow : {m : ℕ} → Messages w m → (Bits w) → (Fin m → Bool)
  | _, .done, _ => Fin.elim0
  | _, .layer cells tail, q =>
    let b := cells[finFunctionFinEquiv (fun i => finTwoEquiv.symm (q i))].2
    Fin.cons b (tail.follow (shift q b))

private theorem follow_ok (ps : List (Bag w)) (q : Bits w) (h : 0 < ((build ps).get q).1) :
    valid ps q ((build ps).follow q) = true := by
  induction ps generalizing q with
  | nil => rfl
  | cons p ps ih =>
    let c (b : Bool) := if p (Fin.snoc q b) then ((build ps).get (shift q b)).1 else 0
    rw [step] at h
    change 0 < c false + c true at h
    let b := decide (c false = 0)
    have hp : 0 < c b := by by_cases h₀ : c false = 0 <;> simp [b, h₀] <;> omega
    have hg : p (Fin.snoc q b) = true := by by_contra! he; simp [c, he] at hp
    have hc : 0 < ((build ps).get (shift q b)).1 := by simpa [c, hg] using hp
    have eq : (build (p :: ps)).follow q = Fin.cons b ((build ps).follow (shift q b)) := by
      change Fin.cons (α := fun _ : Fin (ps.length + 1) => Bool) (((build (p :: ps)).get q).2)
        ((build ps).follow (shift q (((build (p :: ps)).get q).2))) = _
      rw [step]
    rw [eq]; simp [valid, hg, ih _ hc]

/-- **Global tape verdict.** For `m` predicates on consecutive `w+1` bit bags, the original
tape has `w+m` positions. Split it without duplication into the first separator and the fresh
suffix, and check every bag. With zero bags there are no restrictions on the initial bits.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.2, Proposition 3.5, p. 53, uses one tape for every constraint. This is the fixed interval
representation used for the exact count here. -/
def common (ps : List (Bag w)) (x : Fin (w + ps.length) → Bool) : Bool :=
  valid ps (x ∘ Fin.castAdd ps.length) (x ∘ Fin.natAdd w)

/-- **Finite original-coordinate interpretation.** Given an entire `w+m`-bit tape, the verdict
at the root equals the direct sliding-window test at zero. Totalizing the input by false beyond
its final index does not make those extra coordinates part of the count.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.2, p. 53. This finite tape correspondence is shown here. -/
theorem common_original (ps : List (Bag w)) (x : Fin (w + ps.length) → Bool) :
    common ps x = checks (fun j => if h : j < w + ps.length then x ⟨j, h⟩ else false) ps 0 := by
  let t (j : ℕ) := if h : j < w + ps.length then x ⟨j, h⟩ else false
  have pfix : (fun i : Fin w => t (0 + i.val)) = x ∘ Fin.castAdd ps.length := by
    funext i; simp [t, show i.val < w + ps.length by omega]; rfl
  have sfix : (fun i : Fin ps.length => t (0 + w + i.val)) = x ∘ Fin.natAdd w := by
    funext i; simp [t, i.isLt]; rfl
  simpa only [pfix, sfix, common] using original ps t 0

/-- **Count and reconstruct in one computation.** Build one cache for the path and enumerate
integer addresses of initial separator assignments. Sum the root counts. For a positive root,
follow the cached pointers and append its fresh bits to the initial state to get one global
tape; if no root is positive return `none`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.2, Proposition 3.5, p. 53, gives a nonconstructive common tape under a union-bound hypothesis.
This conditional counting algorithm needs no such hypothesis. -/
def solve (ps : List (Bag w)) : ℕ × Option (Fin (w + ps.length) → Bool) :=
  let M := build ps
  let qs := List.ofFn (fun j : Fin (2 ^ w) => fun i => finTwoEquiv (finFunctionFinEquiv.symm j i))
  let winner := qs.find? fun q => decide (0 < (M.get q).1)
  (∑ q, (M.get q).1, winner.map fun q => Fin.append q (M.follow q))

private theorem root_count (ps : List (Bag w)) :
    (solve ps).1 = #{x | common ps x = true} := by
  change (∑ q, ((build ps).get q).1) = _
  simp_rw [message_count]
  simp only [card_filter]
  let E := Fin.appendEquiv (α := Bool) w ps.length
  refine Eq.trans ?_ (E.sum_comp (fun x => if common ps x then (1 : ℕ) else 0))
  rw [Fintype.sum_prod_type]
  simp [E, common, Fin.appendEquiv, Function.comp_def]

/-- **Exact global count and successful reconstruction.** For any predicates on a path of
consecutive bags, the returned number is the cardinality of the set of full tapes satisfying
all constraints. The optional tape is absent exactly at count zero; every returned tape passes
the checks on its original coordinates.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.2, Proposition 3.5, p. 53. This equivalence and witness use the path structure, rather than
Vadhan's sufficient small-total-error argument. -/
theorem solve_spec (ps : List (Bag w)) :
    (solve ps).1 = #{x | common ps x = true} ∧ ((solve ps).2 = none ↔ (solve ps).1 = 0) ∧
      ∀ x, (solve ps).2 = some x → common ps x = true := by
  refine ⟨root_count ps, ?_⟩
  let qs := List.ofFn (number w).symm
  have inside (q : Bits w) : q ∈ qs := List.mem_ofFn.mpr ⟨number w q, (number w).symm_apply_apply q⟩
  let M := build ps
  let winner := qs.find? fun q => decide (0 < (M.get q).1)
  change ((winner.map (fun q => Fin.append q (M.follow q))) = none ↔ (∑ q, (M.get q).1) = 0) ∧ _
  constructor
  · simp only [Option.map_eq_none_iff, winner, List.find?_eq_none, decide_eq_true_eq,
      inside, forall_const, not_lt, Nat.le_zero_eq, sum_eq_zero_iff_of_nonneg (fun q _ =>
        Nat.zero_le (M.get q).1), mem_univ]
  · intro x hx
    change winner.map (fun q => Fin.append q (M.follow q)) = some x at hx
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hx
    have hp := List.find?_some (p := fun q => decide (0 < (M.get q).1)) hq
    simpa [common, Function.comp_def] using follow_ok ps q (of_decide_eq_true hp)

/-- **Stored message cells.** Count the lengths of the actual vectors allocated by the cache,
including the branch bit with each count. The implicit empty-tail message uses no cells.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.2, Proposition 3.5, p. 53. This storage metric concerns the local separator solver, not the
nonconstructive union bound. -/
def Messages.slots : {k : ℕ} → Messages w k → ℕ
  | _, .done => 0
  | _, .layer cells tail => cells.toArray.size + tail.slots

/-- **Width-sensitive table sizes.** A path with `m` predicates and adjacent overlap `w`
uses exactly `m*2^w` cached cells. An individual separator count for `m` fresh positions is at
most `2^m`, whereas brute force on the complete tape ranges over `2^(w+m)` assignments.
The table construction tries both fresh bits per cell; input-predicate costs and indexing
implementation are not a machine-time assertion.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.2, Proposition 3.5, p. 53. These are bounds for the interval representation and stored
witnesses supplied here. -/
theorem resources (ps : List (Bag w)) : (build ps).slots = ps.length * 2 ^ w ∧
    (∀ q, ((build ps).get q).1 ≤ 2 ^ ps.length) ∧
      Fintype.card (Fin (w + ps.length) → Bool) = 2 ^ (w + ps.length) := by
  have size : (build ps).slots = ps.length * 2 ^ w := by
    induction ps with
    | nil => simp [build, Messages.slots]
    | cons p ps ih => simp [build, Messages.slots, ih, Nat.add_mul, Nat.add_comm]
  refine ⟨size, fun q => ?_, by simp⟩
  rw [message_count]
  simpa using (card_le_univ (univ.filter (fun r => valid ps q r = true)))

end SeparatorTapeCounting
