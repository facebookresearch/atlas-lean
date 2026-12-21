/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# First cover and uncovered weight

Selecting a set advances the clock, then covers its elements. Before it finishes, all
not-yet-covered elements pay for that step. Summing these charges up to the first cover
is exactly the weighted first-cover objective. On a partial order the clock for an unhit
element stops at the end of that prefix, *not* at a fictitious free first cover.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MinSumSetCover

open Finset

variable {ι α A : Type*} [DecidableEq ι] [DecidableEq α] [AddCommMonoid A]

/-- **First covering set and its completion time.** Return the first original set ID
whose set contains the element and the total duration through that set. With unit durations
this is its one-based position. An uncovered element returns `none`.

Source: F. Happach and A. S. Schulz, *Approximation Algorithms and LP Relaxations for Scheduling
Problems Related to Min-Sum Set Cover*, arXiv:2001.07011v1 (2020), [§1, p.
2](https://arxiv.org/pdf/2001.07011v1#page=2), for the first-cover time and its variant with set
costs and element weights. -/
def firstHit (F : ι → Finset α) (d : ι → ℕ) (x : α) : List ι → Option (ι × ℕ)
  | [] => none
  | j::l => if x ∈ F j then some (j,d j) else (firstHit F d x l).map (fun (i,t) => (i,d j+t))

omit [DecidableEq ι] in
/-- **The first hit is an actual earliest incidence.** The prefix consists exclusively
of sets missing the element, and its durations plus that of the reported set give its
exact completion time. This also specifies the ID when several sets finish simultaneously.

Source: the first-incidence objective of F. Happach and A. S. Schulz, *Approximation Algorithms
and LP Relaxations for Scheduling Problems Related to Min-Sum Set Cover*, arXiv:2001.07011v1
(2020), [§1](https://arxiv.org/pdf/2001.07011v1#page=2); the indexed certificate is verified
here. -/
theorem firstHit_iff (F : ι → Finset α) (d : ι → ℕ) (x : α) (l : List ι) (j : ι) (t : ℕ) :
    firstHit F d x l = some (j,t) ↔ ∃ pre post, l = pre ++ j::post ∧ x ∈ F j ∧
      (∀ i ∈ pre, x ∉ F i) ∧ (pre.map d).sum + d j = t := by
  induction l generalizing t with
  | nil => simp [firstHit]
  | cons i l ih =>
    by_cases hit : x ∈ F i
    · rw [firstHit,ite_eq_left hit]; constructor
      · intro eq; cases eq; exact ⟨[],l,rfl,hit,by simp,by simp⟩
      · rintro ⟨pre,post,eq,hj,miss,tot⟩; cases pre with
        | nil => cases eq; simpa using congrArg (fun t => some (j,t)) tot
        | cons a pre => obtain ⟨rfl,_⟩ := List.cons.inj eq; exact (miss i (.head _) hit).elim
    · rw [firstHit,ite_eq_right hit]; constructor
      · intro ok; obtain ⟨⟨z,s⟩,h,e⟩ := Option.map_eq_some_iff.mp ok
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        obtain ⟨pre,post,rfl,hj,miss,rfl⟩ := (ih s).mp h
        exact ⟨i::pre,post,rfl,hj,by simpa using And.intro hit miss,by simp [Nat.add_assoc]⟩
      · rintro ⟨pre,post,eq,hj,miss,tot⟩; cases pre with
        | nil => cases eq; exact (hit hj).elim
        | cons a pre =>
          obtain ⟨rfl,e⟩ := List.cons.inj eq
          have h := (ih _).mpr ⟨pre,post,e,hj,fun z m => miss z (.tail _ m),rfl⟩
          rw [h]; simpa [Nat.add_assoc] using congrArg (fun t => some (j,t)) tot

/-- **Time paid by one element during a prefix.** On a miss this is the duration of the
entire prefix; on a hit it is the time through the first set containing the element.

Source: derived here from the first-cover objective of F. Happach and A. S. Schulz,
*Approximation Algorithms and LP Relaxations for Scheduling Problems Related to Min-Sum Set
Cover*, arXiv:2001.07011v1 (2020), [§1, p. 2](https://arxiv.org/pdf/2001.07011v1#page=2). -/
def elapsed (F : ι → Finset α) (d : ι → ℕ) (x : α) : List ι → ℕ
  | [] => 0
  | j::l => d j + if x ∈ F j then 0 else elapsed F d x l

omit [DecidableEq ι] in
/-- **The prefix clock agrees with the literal first hit.** On full cover orders every
required element uses the `some` branch; the fallback is useful only for prefix accounting.

Source: verified here for the covering time of F. Happach and A. S. Schulz, *Approximation
Algorithms and LP Relaxations for Scheduling Problems Related to Min-Sum Set Cover*,
arXiv:2001.07011v1 (2020), [§1](https://arxiv.org/pdf/2001.07011v1#page=2). -/
theorem elapsed_eq (F : ι → Finset α) (d : ι → ℕ) (x : α) (l : List ι) :
    elapsed F d x l = ((firstHit F d x l).map Prod.snd).getD ((l.map d).sum) := by
  induction l with
  | nil => rfl
  | cons i l ih => by_cases h : x ∈ F i
                   · simp [firstHit,elapsed,h]
                   · rw [elapsed,firstHit,ite_eq_right h,ite_eq_right h,ih]
                     cases firstHit F d x l <;> rfl

/-- **Uncovered weight after a subset of IDs.** Sum weights of elements in the specified
universe that still belong to none of the selected sets. This depends only on the subset,
not on the order by which it was reached.

Source: weighted first-cover model of F. Happach and A. S. Schulz, *Approximation Algorithms and
LP Relaxations for Scheduling Problems Related to Min-Sum Set Cover*, arXiv:2001.07011v1 (2020),
[§1, p. 2](https://arxiv.org/pdf/2001.07011v1#page=2); the residual accounting is proved here. -/
def residual (F : ι → Finset α) (U : Finset α) (w : α → A) (S : Finset ι) : A :=
  ∑ x ∈ U.filter (fun x => ∀ i ∈ S, x ∉ F i), w x

/-- **Sum of weighted prefix clocks.** This auxiliary cost agrees with the actual
first-cover objective on feasible permutations and is defined for every partial list.

Source: based on the weighted covering-cost objective in F. Happach and A. S. Schulz,
*Approximation Algorithms and LP Relaxations for Scheduling Problems Related to Min-Sum Set
Cover*, arXiv:2001.07011v1 (2020), [§1](https://arxiv.org/pdf/2001.07011v1#page=2). -/
def prefixCost (F : ι → Finset α) (U : Finset α) (w : α → A) (d : ι → ℕ) (l : List ι) : A :=
  ∑ x ∈ U, elapsed F d x l • w x

omit [DecidableEq ι] in
private theorem elapsed_snoc (F : ι → Finset α) (d : ι → ℕ) (x : α) (l : List ι) (j : ι) :
    elapsed F d x (l ++ [j]) = elapsed F d x l + if ∀ i ∈ l, x ∉ F i then d j else 0 := by
  induction l with
  | nil => simp [elapsed]
  | cons i l ih => by_cases h : x ∈ F i <;> simp [elapsed,h,ih,Nat.add_assoc]

/-- **A step charges the weight still uncovered before it runs.** The newly appended
set charges every currently waiting element, including those it covers at the end of
this very step. With unit processing times each such weight is charged exactly once.

Source: identity proved here for the pipelined covering cost of F. Happach and A. S. Schulz,
*Approximation Algorithms and LP Relaxations for Scheduling Problems Related to Min-Sum Set
Cover*, arXiv:2001.07011v1 (2020), [§1, p. 2](https://arxiv.org/pdf/2001.07011v1#page=2). -/
theorem prefix_snoc (F : ι → Finset α) (U : Finset α) (w : α → A) (d : ι → ℕ) (l : List ι) (j : ι) :
    prefixCost F U w d (l ++ [j]) = prefixCost F U w d l + d j • residual F U w l.toFinset := by
  simp only [prefixCost,elapsed_snoc,add_nsmul,Finset.sum_add_distrib,residual,Finset.sum_filter,
    Finset.smul_sum]; congr 1; apply sum_congr rfl; intro x _
  by_cases h : ∀ i ∈ l, x ∉ F i <;> simp [h]


omit [DecidableEq ι] in
/-- **A reported unit-time hit gives its first list index plus one.** In particular time
one means that the first selected set covered the element, not that it waited a full
step after that set. Ties in set contents do not change which ID was encountered first.

Source: the static cover-position definition in F. Happach and A. S. Schulz, *Approximation
Algorithms and LP Relaxations for Scheduling Problems Related to Min-Sum Set Cover*,
arXiv:2001.07011v1 (2020), [§1, p. 2](https://arxiv.org/pdf/2001.07011v1#page=2). -/
theorem unit_hit_time (F : ι → Finset α) (x : α) {l : List ι} {j t}
    (h : firstHit F (fun _ => 1) x l = some (j, t)) :
    t = l.findIdx (fun i => decide (x ∈ F i)) + 1 := by
  induction l generalizing j t with
  | nil => cases h
  | cons i l ih =>
    by_cases yes : x ∈ F i
    · rw [firstHit,ite_eq_left yes,Option.some.injEq] at h; cases h; simp [List.findIdx_cons,yes]
    · rw [firstHit,ite_eq_right yes] at h
      obtain ⟨⟨b,s⟩,tail,eq⟩ := Option.map_eq_some_iff.mp h
      have clock := ih tail; have tm := congrArg Prod.snd eq
      change 1+s = t at tm; simp [List.findIdx_cons,yes]; omega

end Cslib.Algorithms.Lean.MinSumSetCover
