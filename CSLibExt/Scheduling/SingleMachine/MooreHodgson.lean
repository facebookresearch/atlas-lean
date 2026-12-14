/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Scheduling.SingleMachine.EarliestDueDate
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Monoid.Basic
import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Basic

/-!
# The Moore–Hodgson algorithm for `1 ‖ ∑ Uⱼ`

On a single machine with all jobs available at time `0`, the Moore–Hodgson algorithm finds a
largest set of jobs that can all complete no later than their due dates: it scans the jobs in
earliest-due-date order, keeps them, and whenever the kept set becomes infeasible discards a job
of maximum processing time. Some schedule whose on-time jobs are exactly this set (in a feasible
order) followed by the remaining jobs minimizes the number of tardy jobs, the objective
`1 ‖ ∑ Uⱼ` of Moore 1968 and Hodgson. The theorems below are for a finite job type, processing
times and due dates in a linearly ordered additive commutative group, and nonnegative processing
times.

## Main definitions

* `numTardy`: the number of jobs of the whole job type that are tardy in a list.
* `onTimeSet`: the jobs of the whole job type completed no later than their due dates in a list.
* `FeasibleSet`: the sets of jobs that some list completes on time.
* `eddOrder`: an earliest-due-date ordering of all (finitely many) jobs.
* `mooreHodgsonStep`: one greedy step, inserting a job and dropping a longest job if late.
* `mooreHodgson`: the greedy on-time set of the Moore–Hodgson algorithm.

## Main results

* `mooreHodgson_feasible`: for nonnegative processing times, the greedy set can be scheduled on
  time.
* `mooreHodgson_maximal`: for nonnegative processing times, the greedy set is a largest feasible
  set.
* `mooreHodgson_optimal`: for nonnegative processing times, some schedule attains the fewest
  tardy jobs with the greedy set on time.

## References

* J. M. Moore, "An n job, one machine sequencing algorithm for minimizing the number of late
  jobs", Management Science 15(1), 1968.
-/

@[expose] public section

namespace Cslib.Scheduling.SingleMachine

/-- Number of tardy jobs for `1 ‖ ∑ Uⱼ`: every job of the finite type `J` is classified once
by `completionTime p σ j` (first occurrence if `j` repeats in `σ`, the total duration of `σ`
if `j` is absent). For a full schedule this is its number of tardy jobs. -/
def numTardy {J R : Type*} [DecidableEq J] [Fintype J]
    [AddCommGroup R] [LinearOrder R] (p d : J → R) (σ : List J) : ℕ :=
  (Finset.univ.filter (fun j => d j < completionTime p σ j)).card

/-- On-time jobs for `1 ‖ ∑ Uⱼ`: every job of the finite type `J` is classified once by
`completionTime p σ j` (first occurrence if `j` repeats in `σ`, the total duration of `σ`
if `j` is absent). For a full schedule this is its on-time set. -/
def onTimeSet {J R : Type*} [DecidableEq J] [Fintype J]
    [AddCommGroup R] [LinearOrder R] (p d : J → R) (σ : List J) : Finset J :=
  Finset.univ.filter (fun j => completionTime p σ j ≤ d j)

/-- Sets of jobs that some duplicate-free list of exactly that set completes on time for
`1 ‖ ∑ Uⱼ`. -/
def FeasibleSet {J R : Type*} [DecidableEq J] [Fintype J]
    [AddCommGroup R] [LinearOrder R] (p d : J → R) (S : Finset J) : Prop :=
  ∃ σ : List J, σ.Nodup ∧ (∀ j, j ∈ σ ↔ j ∈ S) ∧ ∀ j ∈ S, completionTime p σ j ≤ d j

/-- An earliest-due-date ordering of all (finitely many) jobs; ties are broken by the chosen
witness, not specified further. -/
noncomputable def eddOrder {J R : Type*} [DecidableEq J] [Fintype J]
    [AddCommGroup R] [LinearOrder R] (d : J → R) : List J :=
  Classical.choose (exists_isSchedule_pairwise_dueDate_le d)

/-- The EDD order is a schedule sorted by due date. -/
theorem eddOrder_spec {J R : Type*} [DecidableEq J] [Fintype J]
    [AddCommGroup R] [LinearOrder R] (d : J → R) :
    IsSchedule (eddOrder d) ∧ (eddOrder d).Pairwise fun i j => d i ≤ d j :=
  Classical.choose_spec (exists_isSchedule_pairwise_dueDate_le d)

/-- One Moore–Hodgson step: insert `j`; if the enlarged set's total processing time exceeds
`d j`, drop a longest job of the enlarged set. -/
noncomputable def mooreHodgsonStep {J R : Type*} [DecidableEq J] [Fintype J]
    [AddCommGroup R] [LinearOrder R] (p d : J → R) (S : Finset J) (j : J) : Finset J :=
  if (∑ i ∈ insert j S, p i) ≤ d j then insert j S
  else (insert j S).erase
    (Classical.choose ((insert j S).exists_max_image p ⟨j, Finset.mem_insert_self j S⟩))

/-- The Moore–Hodgson greedy on-time set for `1 ‖ ∑ Uⱼ`. -/
noncomputable def mooreHodgson {J R : Type*} [DecidableEq J] [Fintype J]
    [AddCommGroup R] [LinearOrder R] (p d : J → R) : Finset J :=
  (eddOrder d).foldl (mooreHodgsonStep p d) ∅

private theorem _mh_dueDate_le_of_mem_take {J R : Type*}
    [DecidableEq J] [LinearOrder R] {d : J → R} {τ : List J}
    (hτ : τ.Pairwise fun i j => d i ≤ d j) {j k : J}
    (hj : j ∈ τ) (hk : k ∈ τ.take (τ.idxOf j + 1)) :
    d k ≤ d j := by
  by_cases hkj : k = j
  · exact hkj ▸ le_rfl
  have hkτ : k ∈ τ := List.mem_of_mem_take hk
  have hlt : τ.idxOf k < τ.idxOf j := by
    have hle := (List.mem_take_iff_idxOf_lt hkτ).1 hk
    have hne : τ.idxOf k ≠ τ.idxOf j :=
      fun h => hkj ((List.idxOf_inj hkτ).1 h)
    omega
  have hk' : k ∈ τ.take (τ.idxOf j) :=
    (List.mem_take_iff_idxOf_lt hkτ).2 hlt
  have hj' : j ∈ τ.drop (τ.idxOf j) := by
    rw [List.drop_eq_getElem_cons (List.idxOf_lt_length_of_mem hj)]
    rw [List.getElem_idxOf]
    exact List.mem_cons_self
  exact hτ.rel_of_mem_take_of_mem_drop hk' hj'

private theorem _mh_completionTime_eq_sum_toFinset {J R : Type*}
    [DecidableEq J] [AddCommMonoid R] (p : J → R) {σ : List J}
    (hσ : σ.Nodup) (j : J) :
    completionTime p σ j =
      ∑ i ∈ (σ.take (σ.idxOf j + 1)).toFinset, p i :=
  (List.sum_toFinset p (hσ.sublist (List.take_sublist _ _))).symm

private theorem _mh_step_D {J R : Type*} [DecidableEq J]
    [Fintype J] [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R]
    (p d : J → R) (hp : ∀ j, 0 ≤ p j) (S : Finset J) (j : J)
    (hjS : j ∉ S) (hmax : ∀ i ∈ S, d i ≤ d j)
    (hD : ∀ k ∈ S,
      ∑ i ∈ S.filter (fun i => d i ≤ d k), p i ≤ d k) :
    mooreHodgsonStep p d S j ⊆ insert j S ∧
    ∀ k ∈ mooreHodgsonStep p d S j,
      ∑ i ∈ (mooreHodgsonStep p d S j).filter
        (fun i => d i ≤ d k), p i ≤ d k := by
  unfold mooreHodgsonStep
  by_cases h : (∑ i ∈ insert j S, p i) ≤ d j
  · simp only [ite_eq_left h]
    constructor
    · intro x hx
      exact hx
    · intro k hk
      rw [Finset.mem_insert] at hk
      cases hk with
      | inl hk_eq =>
        have hsymm := hk_eq.symm
        subst hsymm
        have hall : ∀ x ∈ insert j S, d x ≤ d j := by
          intro x hx
          rw [Finset.mem_insert] at hx
          cases hx with
          | inl heq =>
            have hsymm := heq.symm
            subst hsymm
            exact le_rfl
          | inr hxs =>
            exact hmax x hxs
        have hfil :
            (insert j S).filter (fun i => d i ≤ d j) =
              insert j S :=
          Finset.filter_true_of_mem hall
        rw [hfil]
        exact h
      | inr hkS =>
        by_cases hd : d j ≤ d k
        · have hkj : d k ≤ d j := hmax k hkS
          have heq : d j = d k := le_antisymm hd hkj
          have hfil :
              (insert j S).filter (fun i => d i ≤ d k) =
                insert j (S.filter (fun i => d i ≤ d k)) := by
            simp [Finset.filter_insert, hd]
          rw [hfil]
          have hjf :
              j ∉ S.filter (fun i => d i ≤ d k) := by
            intro hmem
            exact hjS (Finset.mem_filter.mp hmem).1
          rw [Finset.sum_insert hjf]
          have hsub :
              S.filter (fun i => d i ≤ d k) ⊆ S :=
            Finset.filter_subset _ _
          have hle :
              ∑ i ∈ S.filter (fun i => d i ≤ d k), p i ≤
                ∑ i ∈ S, p i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              fun i _ _ => hp i
          have hadd :
              p j + ∑ i ∈ S.filter (fun i => d i ≤ d k), p i ≤
                p j + ∑ i ∈ S, p i :=
            add_le_add_right hle (p j)
          have hsumT :
              ∑ i ∈ insert j S, p i = p j + ∑ i ∈ S, p i :=
            Finset.sum_insert hjS
          calc p j + ∑ i ∈ S.filter (fun i => d i ≤ d k), p i
              ≤ p j + ∑ i ∈ S, p i := hadd
            _ = ∑ i ∈ insert j S, p i := hsumT.symm
            _ ≤ d j := h
            _ = d k := heq
        · have hfil :
              (insert j S).filter (fun i => d i ≤ d k) =
                S.filter (fun i => d i ≤ d k) := by
            simp [Finset.filter_insert, hd]
          rw [hfil]
          exact hD k hkS
  · simp only [ite_eq_right h]
    set m := Classical.choose
      ((insert j S).exists_max_image p
        ⟨j, Finset.mem_insert_self j S⟩) with hm_def
    have hm_spec := Classical.choose_spec
      ((insert j S).exists_max_image p
        ⟨j, Finset.mem_insert_self j S⟩)
    rw [←hm_def] at hm_spec
    obtain ⟨hm_mem, hm_max⟩ := hm_spec
    constructor
    · exact Finset.erase_subset _ _
    · intro k hk
      rw [Finset.mem_erase] at hk
      obtain ⟨hkm, hkT⟩ := hk
      rw [Finset.mem_insert] at hkT
      cases hkT with
      | inl hk_eq =>
        have hsymm := hk_eq.symm
        subst hsymm
        have hall :
            ∀ x ∈ (insert j S).erase m, d x ≤ d j := by
          intro x hx
          have hxT : x ∈ insert j S :=
            (Finset.mem_erase.mp hx).2
          rw [Finset.mem_insert] at hxT
          cases hxT with
          | inl heq =>
            have hsymm := heq.symm
            subst hsymm
            exact le_rfl
          | inr hxs =>
            exact hmax x hxs
        have hfil :
            ((insert j S).erase m).filter
              (fun i => d i ≤ d j) =
              (insert j S).erase m :=
          Finset.filter_true_of_mem hall
        rw [hfil]
        have hSne : S.Nonempty := by
          by_contra hcon
          have hall' : ∀ x, x ∉ S :=
            fun x hx => hcon ⟨x, hx⟩
          have hmT := hm_mem
          rw [Finset.mem_insert] at hmT
          cases hmT with
          | inl heq =>
            exact hkm heq.symm
          | inr hms =>
            exact hall' m hms
        obtain ⟨kmax, hkmem, hkmax⟩ :=
          S.exists_max_image d hSne
        have hfilS :
            S.filter (fun i => d i ≤ d kmax) = S :=
          Finset.filter_true_of_mem hkmax
        have hDkmax :
            ∑ i ∈ S.filter (fun i => d i ≤ d kmax), p i ≤
              d kmax :=
          hD kmax hkmem
        rw [hfilS] at hDkmax
        have hmaxk : d kmax ≤ d j := hmax kmax hkmem
        have hsumS : ∑ i ∈ S, p i ≤ d j :=
          le_trans hDkmax hmaxk
        have hadd :
            p m + ∑ i ∈ (insert j S).erase m, p i =
              ∑ i ∈ insert j S, p i :=
          Finset.add_sum_erase _ _ hm_mem
        have hsumT :
            ∑ i ∈ insert j S, p i = p j + ∑ i ∈ S, p i :=
          Finset.sum_insert hjS
        have hle : p j ≤ p m :=
          hm_max j (Finset.mem_insert_self j S)
        have h1 :
            p m + ∑ i ∈ (insert j S).erase m, p i =
              p j + ∑ i ∈ S, p i := by
          rw [hadd, hsumT]
        have h2 :
            p j + ∑ i ∈ S, p i ≤ p m + ∑ i ∈ S, p i :=
          add_le_add_left hle _
        have h3 : p m + ∑ i ∈ S, p i ≤ p m + d j :=
          add_le_add_right hsumS (p m)
        have h4 :
            p m + ∑ i ∈ (insert j S).erase m, p i ≤
              p m + d j := by
          calc p m + ∑ i ∈ (insert j S).erase m, p i
              = p j + ∑ i ∈ S, p i := h1
            _ ≤ p m + ∑ i ∈ S, p i := h2
            _ ≤ p m + d j := h3
        have h5 :
            ∑ i ∈ (insert j S).erase m, p i ≤ d j :=
          (add_le_add_iff_left (p m)).mp h4
        exact h5
      | inr hkS =>
        by_cases hd : d j ≤ d k
        · have hkj : d k ≤ d j := hmax k hkS
          have heq : d j = d k := le_antisymm hd hkj
          have hfilT :
              (insert j S).filter (fun i => d i ≤ d k) =
                insert j (S.filter (fun i => d i ≤ d k)) := by
            simp [Finset.filter_insert, hd]
          have hjf :
              j ∉ S.filter (fun i => d i ≤ d k) := by
            intro hmem
            exact hjS (Finset.mem_filter.mp hmem).1
          have hfilS' :
              ((insert j S).erase m).filter
                (fun i => d i ≤ d k) =
                ((insert j S).filter
                  (fun i => d i ≤ d k)).erase m :=
            Finset.filter_erase _ _ _
          rw [hfilS', hfilT]
          have hmT :
              m ∈
                insert j
                  (S.filter (fun i => d i ≤ d k)) := by
            have hm_cases := Finset.mem_insert.mp hm_mem
            cases hm_cases with
            | inl heq2 =>
              rw [heq2]
              exact Finset.mem_insert_self j _
            | inr hms =>
              have hdm : d m ≤ d j := hmax m hms
              have hdmk : d m ≤ d k :=
                le_trans hdm (le_of_eq heq)
              have hmfil :
                  m ∈ S.filter (fun i => d i ≤ d k) :=
                Finset.mem_filter.mpr ⟨hms, hdmk⟩
              exact Finset.mem_insert_of_mem hmfil
          have hadd :
              p m +
                ∑ i ∈ (insert j
                  (S.filter
                    (fun i => d i ≤ d k))).erase m, p i =
                ∑ i ∈ insert j
                  (S.filter (fun i => d i ≤ d k)), p i :=
            Finset.add_sum_erase _ _ hmT
          have hsumT :
              ∑ i ∈ insert j
                  (S.filter (fun i => d i ≤ d k)), p i =
                p j +
                  ∑ i ∈ S.filter (fun i => d i ≤ d k),
                    p i :=
            Finset.sum_insert hjf
          have hle : p j ≤ p m :=
            hm_max j (Finset.mem_insert_self j S)
          have hDk :
              ∑ i ∈ S.filter (fun i => d i ≤ d k), p i ≤
                d k :=
            hD k hkS
          have h1 :
              p m +
                ∑ i ∈ (insert j
                  (S.filter
                    (fun i => d i ≤ d k))).erase m, p i =
                p j +
                  ∑ i ∈ S.filter (fun i => d i ≤ d k),
                    p i := by
            rw [hadd, hsumT]
          have h2 :
              p j +
                ∑ i ∈ S.filter (fun i => d i ≤ d k), p i ≤
                p m +
                  ∑ i ∈ S.filter (fun i => d i ≤ d k),
                    p i :=
            add_le_add_left hle _
          have h3 :
              p m +
                ∑ i ∈ S.filter (fun i => d i ≤ d k), p i ≤
                p m + d k :=
            add_le_add_right hDk (p m)
          have h4 :
              p m +
                ∑ i ∈ (insert j
                  (S.filter
                    (fun i => d i ≤ d k))).erase m, p i ≤
                p m + d k := by
            calc p m +
                  ∑ i ∈ (insert j
                    (S.filter
                      (fun i => d i ≤ d k))).erase m, p i
                = p j +
                    ∑ i ∈ S.filter (fun i => d i ≤ d k),
                      p i := h1
              _ ≤ p m +
                    ∑ i ∈ S.filter (fun i => d i ≤ d k),
                      p i := h2
              _ ≤ p m + d k := h3
          exact (add_le_add_iff_left (p m)).mp h4
        · have hfilT :
              (insert j S).filter (fun i => d i ≤ d k) =
                S.filter (fun i => d i ≤ d k) := by
            simp [Finset.filter_insert, hd]
          have hfilS' :
              ((insert j S).erase m).filter
                (fun i => d i ≤ d k) =
                ((insert j S).filter
                  (fun i => d i ≤ d k)).erase m :=
            Finset.filter_erase _ _ _
          rw [hfilS', hfilT]
          have hsub :
              (S.filter (fun i => d i ≤ d k)).erase m ⊆
                S.filter (fun i => d i ≤ d k) :=
            Finset.erase_subset _ _
          have hle :
              ∑ i ∈ (S.filter
                (fun i => d i ≤ d k)).erase m, p i ≤
                ∑ i ∈ S.filter (fun i => d i ≤ d k),
                  p i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              fun i _ _ => hp i
          exact le_trans hle (hD k hkS)

/-- Let the job type be finite with decidable equality, and let times take values in a linearly
ordered additive commutative group whose order is compatible with addition. For nonnegative
processing times, let `S ⊆ done.toFinset` satisfy `∑_{i ∈ S, d i ≤ d k} p i ≤ d k` for every
`k ∈ S`. Let `j ∉ done` have due date at least `d x` for every `x ∈ done.toFinset`. Then
`j ∉ S`, the step result satisfies `mooreHodgsonStep p d S j ⊆ (done ++ [j]).toFinset`, and it
satisfies the same inequality for each of its jobs `k`. -/
private theorem _mh_step_D_append {J R : Type*} [DecidableEq J]
    [Fintype J] [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] (p d : J → R)
    (hp : ∀ j, 0 ≤ p j) (done : List J) (S : Finset J)
    (j : J) (hjdone : j ∉ done)
    (hle : ∀ x ∈ done.toFinset, d x ≤ d j)
    (hSsub : S ⊆ done.toFinset)
    (hD : ∀ k ∈ S,
      ∑ i ∈ S.filter (fun i => d i ≤ d k), p i ≤ d k) :
    j ∉ S ∧ mooreHodgsonStep p d S j ⊆ (done ++ [j]).toFinset ∧
    ∀ k ∈ mooreHodgsonStep p d S j,
      ∑ i ∈ (mooreHodgsonStep p d S j).filter
        (fun i => d i ≤ d k), p i ≤ d k := by
  have hjS : j ∉ S := by
    intro hmem
    have hmem2 : j ∈ done.toFinset := hSsub hmem
    have hmem3 : j ∈ done := List.mem_toFinset.mp hmem2
    exact hjdone hmem3
  have hmax : ∀ i ∈ S, d i ≤ d j := by
    intro i hi
    exact hle i (hSsub hi)
  obtain ⟨hsub1, hD1⟩ :=
    _mh_step_D p d hp S j hjS hmax hD
  have hdone : done.toFinset ⊆ (done ++ [j]).toFinset := by simp
  have hinsert : insert j S ⊆ (done ++ [j]).toFinset :=
    Finset.insert_subset (by simp) (hSsub.trans hdone)
  exact ⟨hjS, hsub1.trans hinsert, hD1⟩

private theorem _mh_fold_D {J R : Type*} [DecidableEq J]
    [Fintype J] [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] (p d : J → R)
    (hp : ∀ j, 0 ≤ p j) (done rem : List J) (S : Finset J)
    (heq : eddOrder d = done ++ rem)
    (hSsub : S ⊆ done.toFinset)
    (hD : ∀ k ∈ S,
      ∑ i ∈ S.filter (fun i => d i ≤ d k), p i ≤ d k) :
    (rem.foldl (mooreHodgsonStep p d) S) ⊆
      (eddOrder d).toFinset ∧
    ∀ k ∈ rem.foldl (mooreHodgsonStep p d) S,
      ∑ i ∈ (rem.foldl (mooreHodgsonStep p d) S).filter
        (fun i => d i ≤ d k), p i ≤ d k := by
  induction rem generalizing done S with
  | nil =>
    simp only [List.foldl_nil]
    rw [List.append_nil] at heq
    have hEq : done.toFinset = (eddOrder d).toFinset := by
      rw [←heq]
    constructor
    · rw [hEq] at hSsub
      exact hSsub
    · exact hD
  | cons j rest ih =>
    simp only [List.foldl_cons]
    have hnod : (eddOrder d).Nodup := (eddOrder_spec d).1.1
    have hpair : (eddOrder d).Pairwise fun i j => d i ≤ d j :=
      (eddOrder_spec d).2
    rw [heq] at hnod hpair
    rw [List.nodup_append] at hnod
    obtain ⟨_, _, hdisj⟩ := hnod
    rw [List.pairwise_append] at hpair
    obtain ⟨_, _, hall⟩ := hpair
    have hjrest : j ∈ j :: rest := List.mem_cons_self
    have hjdone : j ∉ done := by
      intro hmem
      exact (hdisj j hmem j hjrest) rfl
    have hle : ∀ x ∈ done.toFinset, d x ≤ d j := by
      intro x hx
      have hx3 : x ∈ done := List.mem_toFinset.mp hx
      exact hall x hx3 j hjrest
    obtain ⟨-, hsub2, hD1⟩ :=
      _mh_step_D_append p d hp done S j hjdone hle hSsub hD
    have hdone1 : eddOrder d = (done ++ [j]) ++ rest := by
      simp [heq, List.append_assoc]
    exact ih (done ++ [j]) _ hdone1 hsub2 hD1

private theorem _mh_D_implies_Feasible {J R : Type*}
    [DecidableEq J] [Fintype J] [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] (p d : J → R)
    (hp : ∀ j, 0 ≤ p j) (S : Finset J)
    (hD : ∀ k ∈ S,
      ∑ i ∈ S.filter (fun i => d i ≤ d k), p i ≤ d k) :
    FeasibleSet p d S := by
  set L := eddOrder d with hLdef
  set σ := L.filter (fun j => decide (j ∈ S)) with hσdef
  have hspec := eddOrder_spec d
  have hnodL : L.Nodup := hspec.1.1
  have hmemL : ∀ j, j ∈ L := hspec.1.2
  have hpairL : L.Pairwise fun i j => d i ≤ d j := hspec.2
  have hnodσ : σ.Nodup := List.Nodup.filter _ hnodL
  have hmem_iff : ∀ j, j ∈ σ ↔ j ∈ S := by
    intro j
    simp only [hσdef, List.mem_filter, decide_eq_true_eq]
    constructor
    · intro h
      exact h.2
    · intro hS
      exact ⟨hmemL j, hS⟩
  have hpairσ : σ.Pairwise fun i j => d i ≤ d j :=
    List.Pairwise.filter _ hpairL
  refine ⟨σ, hnodσ, hmem_iff, ?_⟩
  intro j hjS
  have hjσ : j ∈ σ := (hmem_iff j).mpr hjS
  have hC := _mh_completionTime_eq_sum_toFinset p hnodσ j
  rw [hC]
  have hsub :
      (σ.take (σ.idxOf j + 1)).toFinset ⊆
        S.filter (fun i => d i ≤ d j) := by
    intro x hx
    have hxTake : x ∈ σ.take (σ.idxOf j + 1) :=
      List.mem_toFinset.mp hx
    have hxσ : x ∈ σ := List.mem_of_mem_take hxTake
    have hxS : x ∈ S := (hmem_iff x).mp hxσ
    have hle : d x ≤ d j :=
      _mh_dueDate_le_of_mem_take hpairσ hjσ hxTake
    exact Finset.mem_filter.mpr ⟨hxS, hle⟩
  have hle :
      ∑ i ∈ (σ.take (σ.idxOf j + 1)).toFinset, p i ≤
        ∑ i ∈ S.filter (fun i => d i ≤ d j), p i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun i _ _ => hp i
  exact le_trans hle (hD j hjS)

/-- Let job equality be decidable, and let times take values in a linearly ordered additive
commutative group whose order is compatible with addition. For nonnegative processing times,
if every job of a nonempty finite set `D` occurs in a duplicate-free list `σ`, then some job
`l ∈ D` has completion time in `σ` at least the total processing time of `D` (take `l` to be
the job of `D` that occurs last in `σ`). -/
private theorem _mh_sum_le_completionTime {J R : Type*}
    [DecidableEq J] [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] (p : J → R) (hp : ∀ j, 0 ≤ p j)
    {σ : List J} (hσ : σ.Nodup) {D : Finset J} (hD : D.Nonempty)
    (hmem : ∀ x ∈ D, x ∈ σ) :
    ∃ l ∈ D, ∑ i ∈ D, p i ≤ completionTime p σ l := by
  obtain ⟨l, hlD, hlmax⟩ := D.exists_max_image σ.idxOf hD
  have hsub :
      D ⊆ (σ.take (σ.idxOf l + 1)).toFinset := by
    intro x hxD
    have hle_idx : σ.idxOf x ≤ σ.idxOf l := hlmax x hxD
    have hlt : σ.idxOf x < σ.idxOf l + 1 :=
      Nat.lt_succ_of_le hle_idx
    have hmem_take : x ∈ σ.take (σ.idxOf l + 1) :=
      (List.mem_take_iff_idxOf_lt (hmem x hxD)).mpr hlt
    exact List.mem_toFinset.mpr hmem_take
  refine ⟨l, hlD, ?_⟩
  rw [_mh_completionTime_eq_sum_toFinset p hσ l]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub
    fun i _ _ => hp i

private theorem _mh_Feasible_implies_D {J R : Type*}
    [DecidableEq J] [Fintype J] [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] (p d : J → R)
    (hp : ∀ j, 0 ≤ p j) (S : Finset J)
    (hS : FeasibleSet p d S) :
    ∀ k ∈ S,
      ∑ i ∈ S.filter (fun i => d i ≤ d k), p i ≤ d k := by
  obtain ⟨σ, hnod, hmem, hwit⟩ := hS
  intro k hkS
  set D := S.filter (fun i => d i ≤ d k) with hDdef
  have hkD : k ∈ D := Finset.mem_filter.mpr ⟨hkS, le_rfl⟩
  have hDσ : ∀ x ∈ D, x ∈ σ :=
    fun x hxD => (hmem x).mpr (Finset.mem_filter.mp hxD).1
  obtain ⟨l, hlD, hle1⟩ :=
    _mh_sum_le_completionTime p hp hnod ⟨k, hkD⟩ hDσ
  have hlS : l ∈ S := (Finset.mem_filter.mp hlD).1
  have hle_dl : d l ≤ d k := (Finset.mem_filter.mp hlD).2
  have hwit_l : completionTime p σ l ≤ d l := hwit l hlS
  calc ∑ i ∈ D, p i
      ≤ completionTime p σ l := hle1
    _ ≤ d l := hwit_l
    _ ≤ d k := hle_dl

/-- For nonnegative processing times (finite job type, times in a linearly ordered additive
commutative group), the Moore–Hodgson greedy set is feasible: some ordering of exactly that
set meets every due date. -/
theorem mooreHodgson_feasible {J R : Type*} [DecidableEq J] [Fintype J]
    [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] (p d : J → R) (hp : ∀ j, 0 ≤ p j) :
    FeasibleSet p d (mooreHodgson p d) := by
  have hfold := _mh_fold_D p d hp [] (eddOrder d) ∅ rfl
    (fun x hx => False.elim (Finset.notMem_empty x hx))
    (fun k hk => False.elim (Finset.notMem_empty k hk))
  exact _mh_D_implies_Feasible p d hp _ hfold.2

private theorem _mh_D_subset {J R : Type*} [DecidableEq J]
    [Fintype J] [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] (p d : J → R)
    (hp : ∀ j, 0 ≤ p j) {S T : Finset J} (hTS : T ⊆ S)
    (hD : ∀ k ∈ S,
      ∑ i ∈ S.filter (fun i => d i ≤ d k), p i ≤ d k) :
    ∀ k ∈ T,
      ∑ i ∈ T.filter (fun i => d i ≤ d k), p i ≤ d k := by
  intro k hkT
  have hkS : k ∈ S := hTS hkT
  have hsub : T.filter (fun i => d i ≤ d k) ⊆
      S.filter (fun i => d i ≤ d k) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hTS hx.1, hx.2⟩
  have hle : ∑ i ∈ T.filter (fun i => d i ≤ d k), p i ≤
      ∑ i ∈ S.filter (fun i => d i ≤ d k), p i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun i _ _ => hp i
  exact le_trans hle (hD k hkS)

private theorem _mh_Feasible_subset {J R : Type*}
    [DecidableEq J] [Fintype J] [AddCommGroup R]
    [LinearOrder R] [IsOrderedAddMonoid R] (p d : J → R)
    (hp : ∀ j, 0 ≤ p j) {S T : Finset J} (hTS : T ⊆ S)
    (hS : FeasibleSet p d S) : FeasibleSet p d T := by
  have hD := _mh_Feasible_implies_D p d hp S hS
  have hDT := _mh_D_subset p d hp hTS hD
  exact _mh_D_implies_Feasible p d hp T hDT

private theorem _mh_sum_le_of_max {J R : Type*}
    [DecidableEq J] [Fintype J] [AddCommGroup R]
    [LinearOrder R] [IsOrderedAddMonoid R] (p d : J → R)
    (hp : ∀ j, 0 ≤ p j) {F : Finset J} {j : J}
    (hF : FeasibleSet p d F) (hjF : j ∈ F)
    (hmax : ∀ x ∈ F, d x ≤ d j) :
    ∑ i ∈ F, p i ≤ d j := by
  have hD := _mh_Feasible_implies_D p d hp F hF
  have hfil : F.filter (fun i => d i ≤ d j) = F :=
    Finset.filter_true_of_mem hmax
  have h := hD j hjF
  rw [hfil] at h
  exact h

private theorem _mh_step_opt {J R : Type*}
    [DecidableEq J] [Fintype J] [AddCommGroup R]
    [LinearOrder R] [IsOrderedAddMonoid R] (p d : J → R)
    (hp : ∀ j, 0 ≤ p j) (done : List J) (S : Finset J)
    (j : J) (hjdone : j ∉ done)
    (hle : ∀ x ∈ done.toFinset, d x ≤ d j)
    (hSsub : S ⊆ done.toFinset)
    (hD : ∀ k ∈ S,
      ∑ i ∈ S.filter (fun i => d i ≤ d k), p i ≤ d k)
    (hopt : ∀ F : Finset J, FeasibleSet p d F →
      F ⊆ done.toFinset →
      F.card ≤ S.card ∧
        ∃ S', S' ⊆ S ∧ S'.card = F.card ∧
          ∑ i ∈ S', p i ≤ ∑ i ∈ F, p i) :
    mooreHodgsonStep p d S j ⊆ (done ++ [j]).toFinset ∧
    (∀ k ∈ mooreHodgsonStep p d S j,
      ∑ i ∈ (mooreHodgsonStep p d S j).filter
        (fun i => d i ≤ d k), p i ≤ d k) ∧
    ∀ F : Finset J, FeasibleSet p d F →
      F ⊆ (done ++ [j]).toFinset →
      F.card ≤ (mooreHodgsonStep p d S j).card ∧
        ∃ S', S' ⊆ mooreHodgsonStep p d S j ∧ S'.card = F.card ∧
          ∑ i ∈ S', p i ≤ ∑ i ∈ F, p i := by
  obtain ⟨hjS, hS1sub, hD1⟩ :=
    _mh_step_D_append p d hp done S j hjdone hle hSsub hD
  refine ⟨hS1sub, hD1, ?_⟩
  intro F hF hFsub
  have hFsub_done_of_notMem : j ∉ F → F ⊆ done.toFinset := by
    intro hjF x hx
    have hx2 : x ∈ (done ++ [j]).toFinset := hFsub hx
    have hx3 : x ∈ done ++ [j] := List.mem_toFinset.mp hx2
    rw [List.mem_append] at hx3
    cases hx3 with
    | inl hxdone => exact List.mem_toFinset.mpr hxdone
    | inr hxj =>
      have heq : x = j := by simpa using hxj
      subst heq
      exact False.elim (hjF hx)
  unfold mooreHodgsonStep
  by_cases h : (∑ i ∈ insert j S, p i) ≤ d j
  · simp only [ite_eq_left h]
    have hcard : (insert j S).card = S.card + 1 :=
      Finset.card_insert_of_notMem hjS
    have hsumT : ∑ i ∈ insert j S, p i =
        p j + ∑ i ∈ S, p i :=
      Finset.sum_insert hjS
    by_cases hjF : j ∈ F
    · set F0 := F.erase j with hF0def
      have hjF0 : j ∉ F0 := Finset.notMem_erase j F
      have hFeq : insert j F0 = F := Finset.insert_erase hjF
      have hFcard : F.card = F0.card + 1 := by
        have h1 : (insert j F0).card = F0.card + 1 :=
          Finset.card_insert_of_notMem hjF0
        rw [hFeq] at h1
        omega
      have hF0sub : F0 ⊆ done.toFinset := by
        intro x hx
        have hxne : x ≠ j := (Finset.mem_erase.mp hx).1
        have hxF : x ∈ F := (Finset.mem_erase.mp hx).2
        have hx2 : x ∈ (done ++ [j]).toFinset :=
          hFsub hxF
        have hx3 : x ∈ done ++ [j] :=
          List.mem_toFinset.mp hx2
        rw [List.mem_append] at hx3
        cases hx3 with
        | inl hxdone => exact List.mem_toFinset.mpr hxdone
        | inr hxj =>
          have heq : x = j := by simpa using hxj
          exact False.elim (hxne heq)
      have hF0feas : FeasibleSet p d F0 :=
        _mh_Feasible_subset p d hp
          (Finset.erase_subset j F) hF
      obtain ⟨hle0, S', hsub', hcard', hleS'⟩ :=
        hopt F0 hF0feas hF0sub
      have hjS' : j ∉ S' := fun h => hjS (hsub' h)
      have hsumF : ∑ i ∈ F, p i =
          p j + ∑ i ∈ F0, p i := by
        rw [←hFeq]
        exact Finset.sum_insert hjF0
      constructor
      · omega
      · refine ⟨insert j S', ?_, ?_, ?_⟩
        · intro x hx
          rw [Finset.mem_insert] at hx ⊢
          cases hx with
          | inl heq => exact Or.inl heq
          | inr hxs => exact Or.inr (hsub' hxs)
        · rw [Finset.card_insert_of_notMem hjS']
          omega
        · rw [Finset.sum_insert hjS', hsumF]
          exact add_le_add_right hleS' (p j)
    · have hFsubd : F ⊆ done.toFinset :=
        hFsub_done_of_notMem hjF
      obtain ⟨hle1, S', hsub', hcard', hleS'⟩ :=
        hopt F hF hFsubd
      constructor
      · omega
      · exact ⟨S', fun x hx => Finset.mem_insert_of_mem (hsub' hx),
          hcard', hleS'⟩
  · simp only [ite_eq_right h]
    set m := Classical.choose
      ((insert j S).exists_max_image p
        ⟨j, Finset.mem_insert_self j S⟩) with hm_def
    have hm_spec := Classical.choose_spec
      ((insert j S).exists_max_image p
        ⟨j, Finset.mem_insert_self j S⟩)
    rw [←hm_def] at hm_spec
    obtain ⟨hm_mem, hm_max⟩ := hm_spec
    have hTcard : (insert j S).card = S.card + 1 :=
      Finset.card_insert_of_notMem hjS
    have hS1card : ((insert j S).erase m).card =
        S.card := by
      have h1 : ((insert j S).erase m).card =
          (insert j S).card - 1 :=
        Finset.card_erase_of_mem hm_mem
      omega
    have hsumT : ∑ i ∈ insert j S, p i =
        p j + ∑ i ∈ S, p i :=
      Finset.sum_insert hjS
    have hadd : p m + ∑ i ∈ (insert j S).erase m, p i =
        ∑ i ∈ insert j S, p i :=
      Finset.add_sum_erase _ _ hm_mem
    have hle_jm : p j ≤ p m :=
      hm_max j (Finset.mem_insert_self j S)
    have hlt : d j < ∑ i ∈ insert j S, p i :=
      not_le.mp h
    by_cases hjF : j ∈ F
    · set F0 := F.erase j with hF0def
      have hjF0 : j ∉ F0 := Finset.notMem_erase j F
      have hFeq : insert j F0 = F := Finset.insert_erase hjF
      have hFcard : F.card = F0.card + 1 := by
        have h1 : (insert j F0).card = F0.card + 1 :=
          Finset.card_insert_of_notMem hjF0
        rw [hFeq] at h1
        omega
      have hF0sub : F0 ⊆ done.toFinset := by
        intro x hx
        have hxne : x ≠ j := (Finset.mem_erase.mp hx).1
        have hxF : x ∈ F := (Finset.mem_erase.mp hx).2
        have hx2 : x ∈ (done ++ [j]).toFinset :=
          hFsub hxF
        have hx3 : x ∈ done ++ [j] :=
          List.mem_toFinset.mp hx2
        rw [List.mem_append] at hx3
        cases hx3 with
        | inl hxdone => exact List.mem_toFinset.mpr hxdone
        | inr hxj =>
          have heq : x = j := by simpa using hxj
          exact False.elim (hxne heq)
      have hF0feas : FeasibleSet p d F0 :=
        _mh_Feasible_subset p d hp
          (Finset.erase_subset j F) hF
      obtain ⟨hle0, S', hsub', hcard', hleS'⟩ :=
        hopt F0 hF0feas hF0sub
      have hsumF : ∑ i ∈ F, p i =
          p j + ∑ i ∈ F0, p i := by
        rw [←hFeq]
        exact Finset.sum_insert hjF0
      have hall : ∀ x ∈ F, d x ≤ d j := by
        intro x hx
        have hx2 : x ∈ (done ++ [j]).toFinset :=
          hFsub hx
        have hx3 : x ∈ done ++ [j] :=
          List.mem_toFinset.mp hx2
        rw [List.mem_append] at hx3
        cases hx3 with
        | inl hxdone =>
          exact hle x (List.mem_toFinset.mpr hxdone)
        | inr hxj =>
          have heq : x = j := by simpa using hxj
          subst heq
          exact le_rfl
      have hcard_le : F.card ≤ ((insert j S).erase m).card := by
        by_cases heq0 : F0.card = S.card
        · exfalso
          have hSeq : S' = S :=
            Finset.eq_of_subset_of_card_le hsub' (by omega)
          have hleS : ∑ i ∈ S, p i ≤ ∑ i ∈ F0, p i := by
            rw [←hSeq]
            exact hleS'
          have hsumFle : ∑ i ∈ F, p i ≤ d j :=
            _mh_sum_le_of_max p d hp hF hjF hall
          have h1 : p j + ∑ i ∈ F0, p i ≤ d j := by
            rw [←hsumF]
            exact hsumFle
          have h2 : d j < p j + ∑ i ∈ S, p i := by
            rw [←hsumT]
            exact hlt
          have h3 : p j + ∑ i ∈ F0, p i <
              p j + ∑ i ∈ S, p i :=
            lt_of_le_of_lt h1 h2
          have h4 : ∑ i ∈ F0, p i < ∑ i ∈ S, p i :=
            (add_lt_add_iff_left (p j)).mp h3
          have h5 : ∑ i ∈ S, p i < ∑ i ∈ S, p i :=
            lt_of_le_of_lt hleS h4
          exact absurd h5 (lt_irrefl _)
        · have hlt0 : F0.card < S.card :=
            lt_of_le_of_ne hle0 heq0
          omega
      refine ⟨hcard_le, ?_⟩
      have hlt : S'.card < S.card := by omega
      have hex : ∃ z, z ∈ S ∧ z ∉ S' := by
        by_contra hcon
        have hSS' : S ⊆ S' := by
          intro z hz
          by_contra hzS'
          exact hcon ⟨z, hz, hzS'⟩
        have heq : S = S' := Finset.Subset.antisymm hSS' hsub'
        rw [heq] at hlt
        exact absurd hlt (lt_irrefl _)
      obtain ⟨z, hzS, hzS'⟩ := hex
      have hzj : z ≠ j := fun heq2 => hjS (heq2 ▸ hzS)
      have hm_cases := Finset.mem_insert.mp hm_mem
      cases hm_cases with
      | inl heq =>
        have hcardz : (insert z S').card = F.card := by
          rw [Finset.card_insert_of_notMem hzS']
          omega
        have hsubz : insert z S' ⊆ (insert j S).erase m := by
          intro y hy
          rw [Finset.mem_insert] at hy
          rw [heq, Finset.mem_erase]
          cases hy with
          | inl heq2 =>
            rw [heq2]
            exact ⟨hzj, Finset.mem_insert_of_mem hzS⟩
          | inr hyS' =>
            exact ⟨fun heq2 => hjS (hsub' (heq2 ▸ hyS')),
              Finset.mem_insert_of_mem (hsub' hyS')⟩
        have hsumz : ∑ i ∈ insert z S', p i = p z + ∑ i ∈ S', p i :=
          Finset.sum_insert hzS'
        have hpzj : p z ≤ p j := by
          have hzmax := hm_max z (Finset.mem_insert_of_mem hzS)
          rwa [heq] at hzmax
        have hlez : ∑ i ∈ insert z S', p i ≤ ∑ i ∈ F, p i := by
          rw [hsumz, hsumF]
          exact add_le_add hpzj hleS'
        exact ⟨insert z S', hsubz, hcardz, hlez⟩
      | inr hmS =>
        have hjm : j ≠ m := fun heq2 => hjS (heq2.symm ▸ hmS)
        by_cases hmS' : m ∈ S'
        · have hzm : z ≠ m := fun heq2 => hzS' (heq2.symm ▸ hmS')
          have hjSe : j ∉ S'.erase m :=
            fun h => hjS (hsub' (Finset.mem_erase.mp h).2)
          have hzE : z ∉ insert j (S'.erase m) := by
            rw [Finset.mem_insert]
            rintro (heq2 | hE)
            · exact hzj heq2
            · exact hzS' (Finset.mem_erase.mp hE).2
          have hpos : 0 < S'.card := Finset.card_pos.mpr ⟨m, hmS'⟩
          have hcardy : (insert z (insert j (S'.erase m))).card = F.card := by
            rw [Finset.card_insert_of_notMem hzE,
              Finset.card_insert_of_notMem hjSe,
              Finset.card_erase_of_mem hmS']
            omega
          have hsuby : insert z (insert j (S'.erase m)) ⊆
              (insert j S).erase m := by
            intro y hy
            rw [Finset.mem_insert] at hy
            rw [Finset.mem_erase]
            cases hy with
            | inl heq2 =>
              rw [heq2]
              exact ⟨hzm, Finset.mem_insert_of_mem hzS⟩
            | inr hyj =>
              rw [Finset.mem_insert] at hyj
              cases hyj with
              | inl heq3 =>
                rw [heq3]
                exact ⟨hjm, Finset.mem_insert_self j S⟩
              | inr hyE =>
                obtain ⟨hne, hyS'⟩ := Finset.mem_erase.mp hyE
                exact ⟨hne, Finset.mem_insert_of_mem (hsub' hyS')⟩
          have hsumy : ∑ i ∈ insert z (insert j (S'.erase m)), p i =
              p z + (p j + ∑ i ∈ S'.erase m, p i) := by
            rw [Finset.sum_insert hzE, Finset.sum_insert hjSe]
          have hadd' : p m + ∑ i ∈ S'.erase m, p i = ∑ i ∈ S', p i :=
            Finset.add_sum_erase _ _ hmS'
          have hzym : p z ≤ p m :=
            hm_max z (Finset.mem_insert_of_mem hzS)
          have hley : ∑ i ∈ insert z (insert j (S'.erase m)), p i ≤
              ∑ i ∈ F, p i := by
            rw [hsumy, hsumF]
            have g1 : p z + ∑ i ∈ S'.erase m, p i ≤ ∑ i ∈ S', p i := by
              have g2 : p z + ∑ i ∈ S'.erase m, p i ≤
                  p m + ∑ i ∈ S'.erase m, p i :=
                add_le_add_left hzym _
              rw [hadd'] at g2
              exact g2
            have e1 : p z + (p j + ∑ i ∈ S'.erase m, p i) =
                p j + (p z + ∑ i ∈ S'.erase m, p i) := by
              ac_rfl
            rw [e1]
            exact add_le_add_right (le_trans g1 hleS') (p j)
          exact ⟨insert z (insert j (S'.erase m)), hsuby, hcardy, hley⟩
        · have hjS' : j ∉ S' := fun h => hjS (hsub' h)
          have hcardj : (insert j S').card = F.card := by
            rw [Finset.card_insert_of_notMem hjS']
            omega
          have hsubjj : insert j S' ⊆ (insert j S).erase m := by
            intro y hy
            rw [Finset.mem_insert] at hy
            rw [Finset.mem_erase]
            cases hy with
            | inl heq2 =>
              rw [heq2]
              exact ⟨hjm, Finset.mem_insert_self j S⟩
            | inr hyS' =>
              exact ⟨fun heq2 => hmS' (heq2 ▸ hyS'),
                Finset.mem_insert_of_mem (hsub' hyS')⟩
          have hlej : ∑ i ∈ insert j S', p i ≤ ∑ i ∈ F, p i := by
            rw [Finset.sum_insert hjS', hsumF]
            exact add_le_add_right hleS' (p j)
          exact ⟨insert j S', hsubjj, hcardj, hlej⟩
    · have hFsubd : F ⊆ done.toFinset :=
        hFsub_done_of_notMem hjF
      obtain ⟨hle1, S', hsub', hcard', hleS'⟩ :=
        hopt F hF hFsubd
      constructor
      · omega
      · by_cases hmS' : m ∈ S'
        · have hmS : m ∈ S := hsub' hmS'
          have hjm : j ≠ m := fun heq2 => hjS (heq2.symm ▸ hmS)
          have hjSe : j ∉ S'.erase m :=
            fun h => hjS (hsub' (Finset.mem_erase.mp h).2)
          have hpos : 0 < S'.card := Finset.card_pos.mpr ⟨m, hmS'⟩
          have hcard'' : (insert j (S'.erase m)).card = F.card := by
            rw [Finset.card_insert_of_notMem hjSe,
              Finset.card_erase_of_mem hmS']
            omega
          have hsub'' : insert j (S'.erase m) ⊆
              (insert j S).erase m := by
            intro x hx
            rw [Finset.mem_insert] at hx
            rw [Finset.mem_erase]
            cases hx with
            | inl heq =>
              rw [heq]
              exact ⟨hjm, Finset.mem_insert_self j S⟩
            | inr hxe =>
              obtain ⟨hne, hxS'⟩ := Finset.mem_erase.mp hxe
              exact ⟨hne, Finset.mem_insert_of_mem (hsub' hxS')⟩
          have hsum'' : ∑ i ∈ insert j (S'.erase m), p i =
              p j + ∑ i ∈ S'.erase m, p i :=
            Finset.sum_insert hjSe
          have hadd' : p m + ∑ i ∈ S'.erase m, p i = ∑ i ∈ S', p i :=
            Finset.add_sum_erase _ _ hmS'
          have hle'' : ∑ i ∈ insert j (S'.erase m), p i ≤ ∑ i ∈ F, p i := by
            rw [hsum'']
            have g1 : p j + ∑ i ∈ S'.erase m, p i ≤
                p m + ∑ i ∈ S'.erase m, p i :=
              add_le_add_left hle_jm _
            rw [hadd'] at g1
            exact le_trans g1 hleS'
          exact ⟨insert j (S'.erase m), hsub'', hcard'', hle''⟩
        · refine ⟨S', ?_, hcard', hleS'⟩
          intro x hx
          exact Finset.mem_erase.mpr
            ⟨fun heq => hmS' (heq ▸ hx),
              Finset.mem_insert_of_mem (hsub' hx)⟩

private theorem _mh_fold_opt {J R : Type*}
    [DecidableEq J] [Fintype J] [AddCommGroup R]
    [LinearOrder R] [IsOrderedAddMonoid R] (p d : J → R)
    (hp : ∀ j, 0 ≤ p j) (done rem : List J) (S : Finset J)
    (heq : eddOrder d = done ++ rem)
    (hSsub : S ⊆ done.toFinset)
    (hD : ∀ k ∈ S,
      ∑ i ∈ S.filter (fun i => d i ≤ d k), p i ≤ d k)
    (hopt : ∀ F : Finset J, FeasibleSet p d F →
      F ⊆ done.toFinset →
      F.card ≤ S.card ∧
        ∃ S', S' ⊆ S ∧ S'.card = F.card ∧
          ∑ i ∈ S', p i ≤ ∑ i ∈ F, p i) :
    (rem.foldl (mooreHodgsonStep p d) S) ⊆
      (eddOrder d).toFinset ∧
    (∀ k ∈ rem.foldl (mooreHodgsonStep p d) S,
      ∑ i ∈ (rem.foldl (mooreHodgsonStep p d) S).filter
        (fun i => d i ≤ d k), p i ≤ d k) ∧
    ∀ F : Finset J, FeasibleSet p d F →
      F ⊆ (eddOrder d).toFinset →
      F.card ≤ (rem.foldl (mooreHodgsonStep p d) S).card ∧
        ∃ S', S' ⊆ rem.foldl (mooreHodgsonStep p d) S ∧ S'.card = F.card ∧
          ∑ i ∈ S', p i ≤ ∑ i ∈ F, p i := by
  induction rem generalizing done S with
  | nil =>
    simp only [List.foldl_nil]
    rw [List.append_nil] at heq
    have hEq : done.toFinset = (eddOrder d).toFinset := by
      rw [←heq]
    refine ⟨?_, hD, ?_⟩
    · rw [hEq] at hSsub
      exact hSsub
    · intro F hF hFsub
      rw [←hEq] at hFsub
      exact hopt F hF hFsub
  | cons j rest ih =>
    simp only [List.foldl_cons]
    have hnod : (eddOrder d).Nodup := (eddOrder_spec d).1.1
    have hpair : (eddOrder d).Pairwise fun i j => d i ≤ d j :=
      (eddOrder_spec d).2
    rw [heq] at hnod hpair
    rw [List.nodup_append] at hnod
    obtain ⟨_, _, hdisj⟩ := hnod
    rw [List.pairwise_append] at hpair
    obtain ⟨_, _, hall⟩ := hpair
    have hjrest : j ∈ j :: rest := List.mem_cons_self
    have hjdone : j ∉ done := by
      intro hmem
      exact (hdisj j hmem j hjrest) rfl
    have hle : ∀ x ∈ done.toFinset, d x ≤ d j := by
      intro x hx
      have hx3 : x ∈ done := List.mem_toFinset.mp hx
      exact hall x hx3 j hjrest
    obtain ⟨hS1sub, hD1, hopt1⟩ :=
      _mh_step_opt p d hp done S j hjdone hle hSsub hD hopt
    have hdone1 : eddOrder d = (done ++ [j]) ++ rest := by
      simp [heq, List.append_assoc]
    exact ih (done ++ [j]) _ hdone1 hS1sub hD1 hopt1

private theorem _mh_onTimeSet_feasible {J R : Type*}
    [DecidableEq J] [Fintype J] [AddCommGroup R]
    [LinearOrder R] [IsOrderedAddMonoid R] (p d : J → R)
    (hp : ∀ j, 0 ≤ p j) (τ : List J) (hτ : IsSchedule τ) :
    FeasibleSet p d (onTimeSet p d τ) := by
  apply _mh_D_implies_Feasible p d hp
  intro k hk
  set Dk := (onTimeSet p d τ).filter
    (fun i => d i ≤ d k) with hDkdef
  have hkDk : k ∈ Dk := Finset.mem_filter.mpr ⟨hk, le_rfl⟩
  obtain ⟨l, hlDk, hle1⟩ :=
    _mh_sum_le_completionTime p hp hτ.1 ⟨k, hkDk⟩ fun x _ => hτ.2 x
  have hlOn : l ∈ onTimeSet p d τ :=
    (Finset.mem_filter.mp hlDk).1
  have hle_dl : d l ≤ d k := (Finset.mem_filter.mp hlDk).2
  have hwit_l : completionTime p τ l ≤ d l := by
    simp only [onTimeSet, Finset.mem_filter,
      Finset.mem_univ, true_and] at hlOn
    exact hlOn
  calc ∑ i ∈ Dk, p i
      ≤ completionTime p τ l := hle1
    _ ≤ d l := hwit_l
    _ ≤ d k := hle_dl

private theorem _mh_card_tardy_add_ontime {J R : Type*}
    [DecidableEq J] [Fintype J] [AddCommGroup R]
    [LinearOrder R] (p d : J → R) (σ : List J) :
    numTardy p d σ + (onTimeSet p d σ).card =
      Fintype.card J := by
  have hEq : Finset.univ.filter
      (fun j => d j < completionTime p σ j) =
      Finset.univ.filter
        (fun j => ¬ completionTime p σ j ≤ d j) := by
    apply Finset.ext
    intro j
    simp only [Finset.mem_filter, not_le]
  have hAdd := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset J))
    (p := fun j => completionTime p σ j ≤ d j)
  unfold numTardy onTimeSet
  rw [hEq]
  have huniv : (Finset.univ : Finset J).card =
      Fintype.card J := rfl
  rw [huniv] at hAdd
  rw [add_comm]
  exact hAdd

/-- For nonnegative processing times (finite job type, times in a linearly
    ordered additive commutative group), no feasible set has more jobs than
    the Moore–Hodgson greedy set (which is itself feasible by
    `mooreHodgson_feasible`). -/
theorem mooreHodgson_maximal {J R : Type*} [DecidableEq J] [Fintype J]
    [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] (p d : J → R) (hp : ∀ j, 0 ≤ p j) (S : Finset J)
    (hS : FeasibleSet p d S) : S.card ≤ (mooreHodgson p d).card := by
  have hopt0 : ∀ F : Finset J, FeasibleSet p d F →
      F ⊆ ([] : List J).toFinset →
      F.card ≤ (∅ : Finset J).card ∧
        ∃ S', S' ⊆ (∅ : Finset J) ∧ S'.card = F.card ∧
          ∑ i ∈ S', p i ≤ ∑ i ∈ F, p i := by
    intro F hF hFsub
    have hnil : ([] : List J).toFinset = ∅ := by simp
    rw [hnil] at hFsub
    have hle : F.card ≤ (∅ : Finset J).card :=
      Finset.card_le_card hFsub
    have hle0 : F.card ≤ 0 := by simpa using hle
    have hF0 : F.card = 0 := by omega
    have hFeq : F = ∅ := Finset.card_eq_zero.mp hF0
    subst hFeq
    exact ⟨hle, ∅, Finset.empty_subset ∅, rfl, le_rfl⟩
  have hfold := _mh_fold_opt p d hp [] (eddOrder d) ∅ rfl
    (fun x hx => False.elim (Finset.notMem_empty x hx))
    (fun k hk => False.elim (Finset.notMem_empty k hk))
    hopt0
  obtain ⟨_, _, hoptF⟩ := hfold
  have hSsub : S ⊆ (eddOrder d).toFinset := by
    intro x hx
    rw [List.mem_toFinset]
    exact (eddOrder_spec d).1.2 x
  obtain ⟨hle, _⟩ := hoptF S hS hSsub
  exact hle

/-- For nonnegative processing times (finite job type, times in a linearly
    ordered additive commutative group), there is a schedule in which every
    greedy-set job is on time, whose tardy count is
    `Fintype.card J - (mooreHodgson p d).card`, and no schedule has fewer
    tardy jobs. (The proof schedules a feasible ordering of the greedy set
    first; the statement claims the resulting on-time/tardy counts, not that
    every ordering of the greedy set first is optimal.) -/
theorem mooreHodgson_optimal {J R : Type*} [DecidableEq J] [Fintype J]
    [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] (p d : J → R) (hp : ∀ j, 0 ≤ p j) :
    ∃ σ : List J, IsSchedule σ ∧ (∀ j ∈ mooreHodgson p d, completionTime p σ j ≤ d j) ∧
      numTardy p d σ = Fintype.card J - (mooreHodgson p d).card ∧
      ∀ τ : List J, IsSchedule τ → numTardy p d σ ≤ numTardy p d τ := by
  obtain ⟨σG, hnodG, hmemG, hwitG⟩ :=
    mooreHodgson_feasible p d hp
  set rest := ((Finset.univ : Finset J) \
    mooreHodgson p d).toList with hrestdef
  set σ := σG ++ rest with hσdef
  have hmem_rest : ∀ j, j ∈ rest ↔ j ∈
      (Finset.univ : Finset J) \ mooreHodgson p d := by
    intro j
    rw [hrestdef]
    exact Finset.mem_toList
  have hnod_rest : rest.Nodup := by
    rw [hrestdef]
    exact Finset.nodup_toList _
  have hSched : IsSchedule σ := by
    constructor
    · rw [hσdef, List.nodup_append]
      refine ⟨hnodG, hnod_rest, ?_⟩
      intro a ha b hb hab
      have haG : a ∈ mooreHodgson p d :=
        (hmemG a).mp ha
      have hb2 : b ∈ (Finset.univ : Finset J) \
          mooreHodgson p d :=
        (hmem_rest b).mp hb
      have hbN : b ∉ mooreHodgson p d :=
        (Finset.mem_sdiff.mp hb2).2
      subst hab
      exact hbN haG
    · intro j
      rw [hσdef, List.mem_append]
      by_cases hjG : j ∈ mooreHodgson p d
      · exact Or.inl ((hmemG j).mpr hjG)
      · exact Or.inr ((hmem_rest j).mpr
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjG⟩))
  have hOnTime : ∀ j ∈ mooreHodgson p d,
      completionTime p σ j ≤ d j := by
    intro j hjG
    have hjσG : j ∈ σG := (hmemG j).mpr hjG
    have hCeq := completionTime_append_of_mem p rest hjσG
    rw [hσdef, hCeq]
    exact hwitG j hjG
  have hGsubOn : mooreHodgson p d ⊆ onTimeSet p d σ := by
    intro j hjG
    simp only [onTimeSet, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact hOnTime j hjG
  have hOnSubG : onTimeSet p d σ ⊆ mooreHodgson p d := by
    intro j hjOn
    by_contra hjG
    have hOnFeas : FeasibleSet p d (onTimeSet p d σ) :=
      _mh_onTimeSet_feasible p d hp σ hSched
    have hle : (onTimeSet p d σ).card ≤
        (mooreHodgson p d).card :=
      mooreHodgson_maximal p d hp _ hOnFeas
    have hss : mooreHodgson p d ⊂ onTimeSet p d σ :=
      (Finset.ssubset_iff_of_subset hGsubOn).mpr
        ⟨j, hjOn, hjG⟩
    have hlt : (mooreHodgson p d).card <
        (onTimeSet p d σ).card :=
      Finset.card_lt_card hss
    omega
  have hOnEq : onTimeSet p d σ = mooreHodgson p d :=
    Finset.Subset.antisymm hOnSubG hGsubOn
  have hCardσ : numTardy p d σ +
      (mooreHodgson p d).card = Fintype.card J := by
    have hAdd := _mh_card_tardy_add_ontime p d σ
    rw [hOnEq] at hAdd
    exact hAdd
  have hTardyσ : numTardy p d σ =
      Fintype.card J - (mooreHodgson p d).card := by
    omega
  refine ⟨σ, hSched, hOnTime, hTardyσ, ?_⟩
  intro τ hτ
  have hOnFeasτ : FeasibleSet p d (onTimeSet p d τ) :=
    _mh_onTimeSet_feasible p d hp τ hτ
  have hleτ : (onTimeSet p d τ).card ≤
      (mooreHodgson p d).card :=
    mooreHodgson_maximal p d hp _ hOnFeasτ
  have hAddτ := _mh_card_tardy_add_ontime p d τ
  omega

end Cslib.Scheduling.SingleMachine
