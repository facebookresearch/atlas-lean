/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Parallel.PRAM
public import Init.Data.Vector.Basic
import Init.Data.Vector.Lemmas
import Mathlib.Data.List.SplitBy
import Init.Data.List.Sort.Lemmas

/-!
# Functional reduction of a priority CRCW step to sorting requests

Sort the read requests by address and then processor index. Read the old memory once per
run and replicate that value to each requester. Scatter the replies by processor index.
Sort only the active write requests by the same order and retain the first writer in each
run. The resulting writes implement `stepCRCW`.

`readRunHeads_pairwise` and `writeWinners_pairwise` show that each representative's address
is distinct within its phase; `readReplies_perm` establishes coverage and `readReplies_nodup`
shows that the scatter destinations are distinct. These are address-disjointness facts, not a
timed EREW implementation. In particular, `List.mergeSort`, grouping, replication and scattering
here are sequential reference operations. No bound on parallel time or auxiliary space is
asserted.

## Reference

B. Parhami, *Introduction to Parallel Processing: Algorithms and Architectures*, lecture
slides (Fall 2008), Part II, Chapter 5, slide 8, Theorem 5.1 and its justification:
<https://web.ece.ucsb.edu/~parhami/pres_folder/f32-book-parallel-pres-pt2.pdf>.
-/

public section

set_option autoImplicit false

namespace Cslib.Parallel.PRAM

variable {α : Type*} {p : ℕ}

private def keyLE (r t : ℕ × Fin p) : Bool :=
  decide (r.1 < t.1 ∨ (r.1 = t.1 ∧ r.2 ≤ t.2))

private theorem keyLE_trans (r t u : ℕ × Fin p) : keyLE r t → keyLE t u → keyLE r u := by
  simp only [keyLE, decide_eq_true_eq]
  rintro (hrt | ⟨hrt, hrt'⟩) (htu | ⟨htu, htu'⟩)
  · exact Or.inl (hrt.trans htu)
  · exact Or.inl (htu ▸ hrt)
  · exact Or.inl (hrt ▸ htu)
  · exact Or.inr ⟨hrt.trans htu, hrt'.trans htu'⟩

private theorem keyLE_total (r t : ℕ × Fin p) : keyLE r t || keyLE t r := by
  simp only [Bool.or_eq_true, keyLE, decide_eq_true_eq]
  rcases lt_trichotomy r.1 t.1 with h | h | h
  · exact Or.inl (Or.inl h)
  · exact (le_total r.2 t.2).imp (fun h' => Or.inr ⟨h, h'⟩) (fun h' => Or.inr ⟨h.symm, h'⟩)
  · exact Or.inr (Or.inl h)

private theorem address_le_of_keyLE {r t : ℕ × Fin p} (h : keyLE r t) : r.1 ≤ t.1 := by
  simp only [keyLE, decide_eq_true_eq] at h
  exact h.elim le_of_lt (fun h => le_of_eq h.1)

private def sameAddress (r t : ℕ × Fin p) : Bool := r.1 == t.1

private def requestRuns (requests : List (ℕ × Fin p)) : List (List (ℕ × Fin p)) :=
  (requests.mergeSort keyLE).splitBy sameAddress

private theorem flatten_requestRuns (requests : List (ℕ × Fin p)) :
    (requestRuns requests).flatten = requests.mergeSort keyLE :=
  List.flatten_splitBy _ _

private theorem run_address_eq {requests : List (ℕ × Fin p)} {run : List (ℕ × Fin p)}
    (h : run ∈ requestRuns requests) {r t : ℕ × Fin p} (hr : r ∈ run) (ht : t ∈ run) :
    r.1 = t.1 := by
  have hc : run.IsChain (fun x y => x.1 = y.1) :=
    (List.isChain_of_mem_splitBy h).imp (fun _ => by simp_all [sameAddress])
  cases run with
  | nil => simp at hr
  | cons x xs =>
    have hm := (List.isChain_map Prod.fst).2 hc
    rw [List.map_cons, List.isChain_cons_eq_iff_eq_replicate] at hm
    have heq (y : ℕ × Fin p) (hy : y ∈ x :: xs) : y.1 = x.1 := by
      rcases List.mem_cons.mp hy with rfl | hy
      · rfl
      · have hym : y.1 ∈ xs.map Prod.fst := List.mem_map_of_mem hy
        rw [hm] at hym
        exact (List.mem_replicate.mp hym).2
    exact (heq r hr).trans (heq t ht).symm

private def headAddress (run : List (ℕ × Fin p)) : ℕ :=
  (run.head?.map Prod.fst).getD 0

private theorem runHeads_pairwise (requests : List (ℕ × Fin p)) :
    ((requestRuns requests).filterMap List.head?).Pairwise (fun r t => r.1 < t.1) := by
  have hs : (requestRuns requests).flatten.Pairwise (fun r t => r.1 ≤ t.1) := by
    rw [flatten_requestRuns]
    exact (List.pairwise_mergeSort keyLE_trans keyLE_total requests).imp address_le_of_keyLE
  have horder := (List.pairwise_flatten.mp hs).2.isChain
  have hboundary : (requestRuns requests).IsChain _ :=
    List.isChain_getLast_head_splitBy sameAddress (requests.mergeSort keyLE)
  have hc : (requestRuns requests).IsChain (fun l m => headAddress l < headAddress m) := by
    rw [List.isChain_iff_forall_rel_of_append_cons_cons] at horder hboundary ⊢
    intro l m pre post he
    obtain ⟨hl, hm, hne⟩ := hboundary he
    have hlmem : l ∈ requestRuns requests := by simp [he]
    have heq := run_address_eq hlmem (List.head_mem hl) (List.getLast_mem hl)
    have hle := horder he _ (List.getLast_mem hl) _ (List.head_mem hm)
    have hlt := lt_of_le_of_ne hle (fun e => by simp [sameAddress, e] at hne)
    simpa only [headAddress, List.head?_eq_some_head hl, List.head?_eq_some_head hm,
      Option.map_some, Option.getD_some, heq] using hlt
  let R (l m : List (ℕ × Fin p)) : Prop := headAddress l < headAddress m
  let _ : Trans R R R := ⟨fun h₁ h₂ => Nat.lt_trans h₁ h₂⟩
  have hp : (requestRuns requests).Pairwise R := List.IsChain.pairwise (R := R) hc
  exact hp.filterMap List.head? (fun _ _ h _ hr _ ht => by
    simpa [R, headAddress, hr, ht] using h)

private def readRequests (s : PramProg α p) : List (ℕ × Fin p) :=
  (List.finRange p).map fun i => (s.readAddr i, i)

/-- Read requests grouped by address, in increasing address order. Each run is sorted by processor
index. -/
def readRuns (s : PramProg α p) : List (List (ℕ × Fin p)) :=
  requestRuns (readRequests s)

/-- The head requests of the read runs have strictly increasing addresses. Thus the representative
reads have distinct source cells. -/
theorem readRunHeads_pairwise (s : PramProg α p) :
    ((readRuns s).filterMap List.head?).Pairwise (fun r t => r.1 < t.1) :=
  runHeads_pairwise _

private def replyToRun (mem : ℕ → α) : List (ℕ × Fin p) → List (Fin p × α)
  | [] => []
  | r :: rs =>
    let value := mem r.1
    (r :: rs).map fun t => (t.2, value)

/-- Read the pre-write value at each run's head and replicate it to the requesters of that run,
producing replies tagged by the destination processor. -/
def readReplies (mem : ℕ → α) (s : PramProg α p) : List (Fin p × α) :=
  (readRuns s).flatMap (replyToRun mem)

private theorem replyToRun_eq_map (mem : ℕ → α) {requests : List (ℕ × Fin p)}
    {run : List (ℕ × Fin p)} (h : run ∈ requestRuns requests) :
    replyToRun mem run = run.map (fun r => (r.2, mem r.1)) := by
  cases run with
  | nil => rfl
  | cons r rs =>
    change (r :: rs).map (fun t => (t.2, mem r.1)) = _
    apply List.map_congr_left
    intro t ht
    rw [run_address_eq h (List.mem_cons_self ..) ht]

/-- The read replies contain exactly one entry for each processor, with its requested pre-write
value. In particular their scatter destinations are distinct. -/
theorem readReplies_perm (mem : ℕ → α) (s : PramProg α p) :
    (readReplies mem s).Perm ((List.finRange p).map fun i => (i, mem (s.readAddr i))) := by
  let reply : ℕ × Fin p → Fin p × α := fun r => (r.2, mem r.1)
  have hmap : readReplies mem s = (readRuns s).flatten.map reply := by
    rw [readReplies, List.map_flatten, ← List.flatMap_def]
    exact List.flatMap_congr (fun _ h => replyToRun_eq_map mem h)
  rw [hmap, readRuns, flatten_requestRuns]
  simpa only [readRequests, List.map_map, Function.comp_def, reply] using
    (List.mergeSort_perm (readRequests s) keyLE).map reply

/-- No two reply entries target the same processor's scatter slot. -/
theorem readReplies_nodup (mem : ℕ → α) (s : PramProg α p) :
    ((readReplies mem s).map Prod.fst).Nodup := by
  apply (List.Perm.map Prod.fst (readReplies_perm mem s)).nodup_iff.mpr
  simpa [List.map_map, Function.comp_def] using List.nodup_finRange p

private def scatterOne (out : Vector (Option α) p) (reply : Fin p × α) : Vector (Option α) p :=
  out.set reply.1.val (some reply.2) reply.1.isLt

/-- Scatter the replies to an initially empty array, indexed by processor number. -/
def scatterReads (mem : ℕ → α) (s : PramProg α p) : Vector (Option α) p :=
  (readReplies mem s).foldl scatterOne (Vector.replicate p none)

private theorem scatter_foldl_get (replies : List (Fin p × α)) (out : Vector (Option α) p)
    (i : Fin p) (v : α) (hcorrect : ∀ r ∈ replies, r.1 = i → r.2 = v)
    (hcovered : i ∈ replies.map Prod.fst ∨ out[i.val] = some v) :
    (replies.foldl scatterOne out)[i.val] = some v := by
  induction replies generalizing out with
  | nil => simpa using hcovered
  | cons r rs ih =>
    apply ih _ (fun t ht => hcorrect t (List.mem_cons_of_mem _ ht))
    by_cases hr : r.1 = i
    · right
      simp [scatterOne, hr, hcorrect r (List.mem_cons_self ..) hr]
    · have hne : r.1.val ≠ i.val := fun e => hr (Fin.ext e)
      simpa [scatterOne, hne, Ne.symm hr] using hcovered

/-- Each processor's scatter slot contains the value of its requested address in old memory. -/
theorem scatterReads_get (mem : ℕ → α) (s : PramProg α p) (i : Fin p) :
    (scatterReads mem s)[i.val] = some (mem (s.readAddr i)) := by
  apply scatter_foldl_get
  · intro r hr hi
    obtain ⟨j, -, hj⟩ := List.mem_map.mp ((readReplies_perm mem s).mem_iff.mp hr)
    rw [← hj] at hi ⊢
    exact congrArg (fun j => mem (s.readAddr j)) hi
  · left
    have hm : (i, mem (s.readAddr i)) ∈ readReplies mem s :=
      (readReplies_perm mem s).mem_iff.mpr (List.mem_map_of_mem (List.mem_finRange i))
    exact List.mem_map_of_mem (f := Prod.fst) hm

private def writeRequests (s : PramProg α p) : List (ℕ × Fin p) :=
  (List.finRange p).filterMap fun i => (s.writeAddr i).map (fun a => (a, i))

private theorem mem_writeRequests {s : PramProg α p} {a : ℕ} {i : Fin p} :
    (a, i) ∈ writeRequests s ↔ i ∈ writers s a := by
  simp only [writeRequests, List.mem_filterMap, writers, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨j, -, hj⟩
    cases he : s.writeAddr j with
    | none => simp [he] at hj
    | some b =>
      obtain ⟨rfl, rfl⟩ : b = a ∧ j = i := by simpa [he] using hj
      exact he
  · intro hi
    exact ⟨i, List.mem_finRange i, by simp [hi]⟩

/-- The first request from each address run of active writes, sorted by address and then processor
index. Processors with no write address contribute no request. -/
def writeWinners (s : PramProg α p) : List (ℕ × Fin p) :=
  (requestRuns (writeRequests s)).filterMap List.head?

/-- The selected writers have strictly increasing addresses, so the representative writes have
distinct destination cells. -/
theorem writeWinners_pairwise (s : PramProg α p) :
    (writeWinners s).Pairwise (fun r t => r.1 < t.1) :=
  runHeads_pairwise _

private theorem find?_heads_eq_find?_flatten (a : ℕ) (runs : List (List (ℕ × Fin p)))
    (h : ∀ run ∈ runs, ∀ r ∈ run, ∀ t ∈ run, r.1 = t.1) :
    (runs.filterMap List.head?).find? (fun r => r.1 == a) =
      runs.flatten.find? (fun r => r.1 == a) := by
  induction runs with
  | nil => rfl
  | cons run runs ih =>
    specialize ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    cases run with
    | nil => simpa using ih
    | cons r rs =>
      by_cases hr : r.1 = a
      · simp [hr]
      · have hnone : rs.find? (fun t => t.1 == a) = none := by
          apply List.find?_eq_none.mpr
          intro t ht
          simpa [h _ (List.mem_cons_self ..) t (List.mem_cons_of_mem _ ht) r
            (List.mem_cons_self ..)] using hr
        simp [hr, hnone, ih]

private theorem find?_writeWinners (s : PramProg α p) (a : ℕ) :
    (writeWinners s).find? (fun r => r.1 == a) =
      if h : (writers s a).Nonempty then some (a, (writers s a).min' h) else none := by
  rw [writeWinners, find?_heads_eq_find?_flatten a _ (fun _ h _ hr _ ht => run_address_eq h hr ht),
    flatten_requestRuns]
  let l := (writeRequests s).mergeSort keyLE
  change l.find? (fun r => r.1 == a) = _
  have hmem {i : Fin p} : (a, i) ∈ l ↔ i ∈ writers s a :=
    List.mem_mergeSort.trans mem_writeRequests
  cases hf : l.find? (fun r => r.1 == a) with
  | none =>
    have hnone : ¬ (writers s a).Nonempty := by
      rintro ⟨i, hi⟩
      exact List.find?_eq_none.mp hf (a, i) (hmem.mpr hi) (by simp)
    simp [hnone]
  | some r =>
    obtain ⟨hr, pre, post, hl, hpre⟩ := List.find?_eq_some_iff_append.mp hf
    have ha : r.1 = a := by simpa using hr
    have hwin : r.2 ∈ writers s a := hmem.mp (by simpa [← ha] using List.mem_of_find?_eq_some hf)
    have hne : (writers s a).Nonempty := ⟨r.2, hwin⟩
    have hle (i : Fin p) (hi : i ∈ writers s a) : r.2 ≤ i := by
      have hi' := hmem.mpr hi
      rw [hl, List.mem_append, List.mem_cons] at hi'
      rcases hi' with hp | he | hp
      · have hfalse := hpre (a, i) hp
        simp at hfalse
      · exact le_of_eq (congrArg Prod.snd he).symm
      · have hs := List.pairwise_mergeSort keyLE_trans keyLE_total (writeRequests s)
        change l.Pairwise (fun x y => keyLE x y = true) at hs
        rw [hl, List.pairwise_append] at hs
        have hk := List.rel_of_pairwise_cons hs.2.1 hp
        simpa [keyLE, ha] using hk
    have heq : r.2 = (writers s a).min' hne :=
      le_antisymm (hle _ (Finset.min'_mem _ _)) (Finset.min'_le _ _ hwin)
    rw [dite_eq_left hne, ← heq]
    exact congrArg some (Prod.ext ha rfl)

/-- Form the selected writes from the scattered pre-write replies, then interpret them as a finite
update of the old memory. A query at an address absent from the writes returns the old value. -/
def stepBySorting (mem : ℕ → α) (s : PramProg α p) : ℕ → α :=
  let reads := scatterReads mem s
  let writes := (writeWinners s).filterMap fun (a, i) =>
    reads[i.val].map fun v => (a, s.compute i v)
  fun a => match writes.find? (fun r => r.1 == a) with
    | some r => r.2
    | none => mem a

/-- Sorting, serving and scattering the read requests, then retaining the least-index write
request per address, yields exactly the priority CRCW step on every memory cell. This is a
functional reduction and does not assert an EREW schedule or complexity bound. -/
theorem stepBySorting_eq_stepCRCW (mem : ℕ → α) (s : PramProg α p) :
    stepBySorting mem s = stepCRCW mem s := by
  have hmap : (writeWinners s).filterMap (fun (a, i) =>
      (scatterReads mem s)[i.val].map fun v => (a, s.compute i v)) =
      (writeWinners s).map (fun (a, i) => (a, writeVal mem s i)) := by
    rw [← List.filterMap_eq_map]
    congr 1
    funext r
    rcases r with ⟨a, i⟩
    simp [scatterReads_get, writeVal]
  funext a
  simp only [stepBySorting, hmap, List.find?_map, Function.comp_def, find?_writeWinners, stepCRCW]
  by_cases h : (writers s a).Nonempty <;> simp [h]

end Cslib.Parallel.PRAM
