/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.Kemeny

/-!
# All tied Kemeny rankings from tight subset transitions

The minimum solver stores only one ranking per subset. A separate, optional pass recovers
*all* optimal rankings: a last candidate is admissible exactly when appending it to a
minimum prefix preserves the stored minimum. Nonoptimal full permutations need not be
constructed. The output itself may be factorial in size, for example with no voters.
-/

public section
namespace Cslib.Algorithms.Lean.Kemeny
open Finset List.PairPenalty Online.ListUpdate
open MetaMathlibExt.Complexity.NPComplete.KemenyScore

/-- **Expand only last-candidate edges whose stored cost is tight.** The depth parameter
must equal the current subset cardinality for the ranking interpretation. At depth zero the
raw function returns the empty ranking even for a nonempty subset. The completeness theorem
uses the table built for the same penalties and universe. Identical rankings occur only once.

Source: optional exact tie traceback from the subset minima here. -/
def traceback (p : ℕ → ℕ → ℕ) (tab : Table) : ℕ → Finset ℕ → List (List ℕ)
  | 0,_ => [[]]
  | k+1,S => (S.sort.flatMap fun x =>
      let T := S.erase x
      if (extend p T x (readRow tab T)).1 = (readRow tab S).1 then
        (traceback p tab k T).map (fun l => l++[x]) else []).dedup

/-- **Exact membership in the optimal-ranking traceback.** The family consists of all
and only the permutations of the requested subset that attain its recorded score.

Source: tightness from the Bellman recurrence for directed pair penalties. -/
theorem mem_traceback (p : ℕ → ℕ → ℕ) (U : Finset ℕ) (S : Finset ℕ) (sub : S ⊆ U) (l : List ℕ) :
    let tab := table p U U.card
    l ∈ traceback p tab S.card S ↔ Lists S l ∧ total p l = (readRow tab S).1 := by
  let tab := table p U U.card
  have best (T : Finset ℕ) (h : T ⊆ U) : Best p T (readRow tab T) :=
    read_best _ _ _ _ h (card_le_card h)
  change l ∈ traceback p tab S.card S ↔ Lists S l ∧ total p l = (readRow tab S).1
  generalize eq : S.card = k; induction k generalizing S l with
  | zero =>
    obtain rfl := card_eq_zero.mp eq; have repr := (best ∅ (empty_subset _)).1
    have empty : (readRow tab ∅).2 = [] := by simpa using repr.2
    have val : (readRow tab ∅).1 = 0 := by rw [← (best _ (empty_subset _)).2.1,empty]; rfl
    cases l <;> simp [traceback,Lists,val,total]
  | succ k ih =>
    rw [traceback,List.mem_dedup,List.mem_flatMap]; constructor
    · rintro ⟨x,m,hm⟩; have mem := (S.mem_sort (· ≤ ·)).mp m
      let T := S.erase x; have st : T ⊆ U := (erase_subset ..).trans sub
      have card : T.card = k := by rw [card_erase_of_mem mem,eq]; omega
      dsimp only at hm; split at hm
      next tight =>
        obtain ⟨q,prev,rfl⟩ := List.mem_map.mp hm
        obtain ⟨⟨nd,set⟩,price⟩ := (ih T st q card).mp prev
        have fresh : x ∉ q := by
          intro mq; have mt : x ∈ T := set ▸ List.mem_toFinset.mpr mq; exact notMem_erase x S mt
        refine ⟨⟨List.nodup_append.mpr ⟨nd,by simp,by
          intro a ha b hb
          obtain rfl : b = x := by simpa using hb
          exact fun e => fresh (e ▸ ha)⟩,?_⟩,?_⟩
        · simp [set,T,insert_erase mem]
        · rw [snoc_set p nd,price,set]; exact tight
      next => cases hm
    · rintro ⟨repr,price⟩; rcases l.eq_nil_or_concat' with rfl|⟨q,x,rfl⟩
      · have empty := repr.2; simp only [List.toFinset_nil] at empty; simp [← empty] at eq
      obtain ⟨nd,_,dj⟩ := List.nodup_append.mp repr.1
      have fresh : x ∉ q := fun h => dj x h x (by simp) rfl
      have set : insert x q.toFinset = S := by simpa using repr.2
      have mem : x ∈ S := set ▸ mem_insert_self ..
      let T := S.erase x; have same : q.toFinset = T := by simp [T,← set,fresh]
      have card : T.card = k := by rw [card_erase_of_mem mem,eq]; omega
      have st : T ⊆ U := (erase_subset ..).trans sub; have prev := best T st
      have bound := prev.2.2 q ⟨nd,same⟩
      have last := extend_ok mem prev; have lower := (best S sub).2.2 _ last.1
      rw [last.2] at lower; change (readRow tab S).1 ≤ (readRow tab T).1 + ∑ i ∈ T, p i x at lower
      rw [snoc_set _ nd,same] at price
      have tight : (extend p T x (readRow tab T)).1 = (readRow tab S).1 := by
        change (readRow tab T).1 + ∑ i ∈ T, p i x = _; omega
      refine ⟨x,(S.mem_sort (· ≤ ·)).mpr mem,?_⟩; dsimp only; rw [ite_eq_left tight]
      exact List.mem_map.mpr ⟨q,(ih T st q card).mpr ⟨⟨nd,same⟩,by omega⟩,rfl⟩

/-- **Return all minimum-score consensus rankings**, or reject malformed ballots.
`rankings m votes` is `none` unless every ballot in `votes` is a permutation of
`List.range m`. In that case, with `p = cached m votes` and `U = Finset.range m`, it is
`some (traceback p (table p U m) m U)`.

Source: exact tie traceback over the subset table proved here. -/
def rankings (m : ℕ) (votes : List (List ℕ)) : Option (List (List ℕ)) :=
  if ∀ v ∈ votes, v.Perm (List.range m) then
    let U := range m; let p := cached m votes; some (traceback p (table p U m) m U)
  else none

/-- **Every returned family on valid input contains precisely all actual Kemeny
minimizers.** If every ballot is a permutation of `List.range m` (`WellFormed (m, votes, 0)`),
then `rankings m votes = some out` for a list `out` without duplicates whose members are
exactly the permutations `l` of `List.range m` such that the sum over the ballots `v` of
`inv v l` is at most the sum of `inv v q` for every permutation `q` of `List.range m`.

Source: agreement with the repository's inversion objective and tight subset traceback. -/
theorem rankings_spec {m : ℕ} {votes : List (List ℕ)} (wf : WellFormed (m, votes, 0)) :
    ∃ out, rankings m votes = some out ∧ out.Nodup ∧ ∀ l, l ∈ out ↔ l.Perm (List.range m) ∧
      ∀ q, q.Perm (List.range m) →
        (votes.map (fun v => inv v l)).sum ≤ (votes.map (fun v => inv v q)).sum := by
  let U := range m; let p := cached m votes; let tab := table p U m
  have row : Best p U (readRow tab U) := read_best _ _ _ _ Subset.rfl (by simp [U])
  have eq (q) (h : q.Perm (List.range m)) : total p q = (votes.map (fun v => inv v q)).sum := by
    dsimp [p]; rw [cached_eq]; exact penalty_eq_score _ _ (h.nodup_iff.mpr List.nodup_range)
      (fun v mv => h.trans (wf v mv).symm)
  have valid : ∀ v ∈ votes, v.Perm (List.range m) := wf
  refine ⟨traceback p tab m U,by rw [rankings,ite_eq_left valid],?_,?_⟩
  · cases m with
    | zero => simp [traceback]
    | succ k => exact List.nodup_dedup _
  · intro l; have mem := mem_traceback p U U Subset.rfl l; simp only [U,card_range] at mem
    rw [mem]; constructor
    · rintro ⟨rep,sc⟩; have perm := lists_iff.mp rep; refine ⟨perm,?_⟩
      intro q h; rw [← eq _ perm,← eq _ h,sc]; exact row.2.2 _ (lists_iff.mpr h)
    · rintro ⟨perm,optimal⟩
      refine ⟨lists_iff.mpr perm,le_antisymm ?_ (row.2.2 _ (lists_iff.mpr perm))⟩
      rw [eq _ perm,← row.2.1,eq _ (lists_iff.mp row.1)]; exact optimal _ (lists_iff.mp row.1)

end Cslib.Algorithms.Lean.Kemeny
