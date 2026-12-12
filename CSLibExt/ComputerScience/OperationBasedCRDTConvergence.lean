/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.CausalDelivery
public import CSLibExt.Computability.Distributed.StrongEventualConsistency

import Mathlib.Data.List.Sort

/-!
# Convergence of operation-based CRDTs

Causally valid update lists are normalized by exchanges of concurrent occurrences.
Their effectors respect state equivalence, and delivery preconditions hold after valid prefixes.
Chronological replica lists satisfy causal order, including receipts carrying no update.
Growing traces allow comparison of independently chosen observation ticks.

## Main results

* `Cslib.Distributed.Replication.strongEventualConsistency_of_concurrent_commute`:
  causal, exactly-once eventual delivery with a common initial state, terminating methods,
  compatible effectors and enabledness, and enabled concurrent commutation implies strong
  eventual consistency.

M. Shapiro, N. Preguiça, C. Baquero and M. Zawirski, "Conflict-free replicated data types",
*SSS 2011*, LNCS 6976, Springer, 2011; INRIA research report RR-7687, Theorem 2.2.
-/

public section

namespace Cslib.Distributed.Replication

open LamportClock

private def causalList {R : Type*} (tr : List (Event R)) (xs : List ℕ) : Prop :=
  xs.Nodup ∧
    (∀ u ∈ xs, ∃ issue : Event R, tr[u]? = some issue ∧ issue.recvFrom = none) ∧
    (∀ u ∈ xs, ∀ v, Relation.TransGen (DirectlyBefore tr) v u → v ∈ xs) ∧
    xs.Pairwise (fun a b => ¬Relation.TransGen (DirectlyBefore tr) b a)
private theorem causalList_prefix {R : Type*} {tr : List (Event R)}
    {xs ys : List ℕ} (h : causalList tr (xs ++ ys)) : causalList tr xs := by
  obtain ⟨hn, hi, hc, ho⟩ := h
  obtain ⟨hx, hy, hxy⟩ := List.pairwise_append.mp ho
  refine ⟨hn.of_append_left, ?_, ?_, hx⟩
  · intro u hu
    exact hi u (List.mem_append_left ys hu)
  · intro u hu v hv
    rcases List.mem_append.mp (hc u (List.mem_append_left ys hu) v hv) with h | h
    · exact h
    · exact False.elim (hxy u hu v h hv)
private theorem causalList_predecessors {R : Type*} {tr : List (Event R)}
    (hw : WellFormed tr) {xs zs : List ℕ} {u : ℕ}
    (h : causalList tr (xs ++ u :: zs)) :
    ∀ v, Relation.TransGen (DirectlyBefore tr) v u → v ∈ xs := by
  intro v hv
  have hp : causalList tr (xs ++ [u]) := causalList_prefix (ys := zs) (by
    simpa only [List.append_assoc, List.singleton_append] using h)
  rcases List.mem_append.mp (hp.2.2.1 u (by simp) v hv) with hm | hm
  · exact hm
  · have he : v = u := by simpa using hm
    exact False.elim ((Nat.ne_of_lt (lt_of_transGen_directlyBefore hw hv)) he)
private theorem causalList_valid {R S : Type*} {tr : List (Event R)}
    (initial : S) (applyUpdate : ℕ → S → S) (enabled : ℕ → S → Prop)
    (hw : WellFormed tr)
    (hpre : ∀ (xs : List ℕ) u (issue : Event R),
      validUpdatePrefix tr initial applyUpdate enabled xs →
      tr[u]? = some issue → issue.recvFrom = none → u ∉ xs →
      (∀ v, Relation.TransGen (DirectlyBefore tr) v u → v ∈ xs) →
      enabled u (xs.foldl (fun s v => applyUpdate v s) initial))
    (xs : List ℕ) (h : causalList tr xs) :
    validUpdatePrefix tr initial applyUpdate enabled xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    refine ⟨h.1, h.2.1, ?_⟩
    intro ys u zs he
    subst xs
    have hp := causalList_prefix h
    have hv := ih ys.length (by simp at hn; omega) ys hp rfl
    have hpred := causalList_predecessors hw h
    obtain ⟨issue, hi, he⟩ := h.2.1 u (by simp)
    have hf : u ∉ ys := by
      have hd := h.1
      simp only [List.nodup_append, List.nodup_cons] at hd
      exact fun hu => hd.2.2 u hu u (by simp) rfl
    exact ⟨hpred, hpre ys u issue hv hi he hf hpred⟩
private theorem causalList_swap {R : Type*} {tr : List (Event R)}
    {ps zs : List ℕ} {a b : ℕ} (h : causalList tr (ps ++ a :: b :: zs))
    (hab : ¬Relation.TransGen (DirectlyBefore tr) a b) :
    causalList tr (ps ++ b :: a :: zs) := by
  have hp : (ps ++ a :: b :: zs).Perm (ps ++ b :: a :: zs) :=
    (List.Perm.swap b a zs).append_left ps
  refine ⟨h.1.perm hp, ?_, ?_, ?_⟩
  · intro u hu
    exact h.2.1 u (hp.mem_iff.mpr hu)
  · intro u hu v hv
    exact hp.mem_iff.mp (h.2.2.1 u (hp.mem_iff.mpr hu) v hv)
  · have ho := h.2.2.2
    simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons] at ho ⊢
    grind
private theorem foldl_compatible {S : Type*} (stateEq : Setoid S)
    (applyUpdate : ℕ → S → S)
    (hc : ∀ u s s', stateEq.r s s' → stateEq.r (applyUpdate u s) (applyUpdate u s'))
    (xs : List ℕ) {s s' : S} (h : stateEq.r s s') :
    stateEq.r (xs.foldl (fun s u => applyUpdate u s) s)
      (xs.foldl (fun s u => applyUpdate u s) s') := by
  induction xs generalizing s s' with
  | nil => exact h
  | cons u xs ih => exact ih (hc u s s' h)
private def deliveryAt {R : Type*} [DecidableEq R] (tr : List (Event R))
    (r : R) (p : Event R × ℕ) : Option ℕ :=
  if p.1.proc = r then
    match p.1.recvFrom with
    | none => some p.2
    | some u => (tr[u]?).bind fun issue =>
        if issue.recvFrom = none then some u else none
  else none
private theorem deliveryAt_spec {R : Type*} [DecidableEq R] {tr : List (Event R)}
    {r : R} {e : Event R} {j u : ℕ} (hj : tr[j]? = some e) :
    deliveryAt tr r (e, j) = some u ↔
      e.proc = r ∧ (e.recvFrom = none ∧ j = u ∨ e.recvFrom = some u) ∧
        ∃ issue : Event R, tr[u]? = some issue ∧ issue.recvFrom = none := by
  by_cases hp : e.proc = r
  · cases hr : e.recvFrom with
    | none => simp only [deliveryAt, hp, ↓reduceIte, hr, Option.some.injEq, true_and,
        reduceCtorEq, or_false, iff_self_and]; intro h; subst u; exact ⟨e, hj, hr⟩
    | some v =>
      cases hv : tr[v]? with
      | none => simp only [deliveryAt, hp, ↓reduceIte, hr, hv, Option.bind_none, reduceCtorEq,
          false_and, Option.some.injEq, false_or, true_and, false_iff, not_and,
          not_exists]; intro h; subst u; simp [hv]
      | some issue =>
        by_cases hi : issue.recvFrom = none
        · simp only [deliveryAt, hp, ↓reduceIte, hr, hv, Option.bind_some, hi,
            Option.some.injEq, reduceCtorEq, false_and, false_or, true_and,
            iff_self_and]; intro h; subst u; exact ⟨issue, hv, hi⟩
        · simp only [deliveryAt, hp, ↓reduceIte, hr, hv, Option.bind_some, hi,
            reduceCtorEq, false_and, Option.some.injEq, false_or, true_and, false_iff,
            not_and, not_exists]; intro h; subst u; simpa [hv] using hi
  · simp [deliveryAt, hp]
private theorem transGen_issue {R : Type*} {tr : List (Event R)} {a b : ℕ}
    (h : Relation.TransGen (DirectlyBefore tr) a b) :
    ∃ ea : Event R, tr[a]? = some ea ∧ ea.recvFrom = none := by
  induction h with
  | single h => obtain ⟨ea, eb, ha, hn, _⟩ := h; exact ⟨ea, ha, hn⟩
  | tail _ _ ih => exact ih
private theorem issue_predecessor_delivery {R : Type*} {tr : List (Event R)}
    (hc : CausalDelivery tr) {a b : ℕ}
    (h : Relation.TransGen (DirectlyBefore tr) a b) :
    ∀ eb : Event R, tr[b]? = some eb →
      ∃ k < b, ∃ ek : Event R, tr[k]? = some ek ∧ ek.proc = eb.proc ∧
        (k = a ∨ ek.recvFrom = some a) := by
  induction h with
  | single h =>
    intro eb hb
    obtain ⟨ea, eb', ha, hn, hb', hbn, k, hkb, ek, hk, hp, hr⟩ := h
    obtain rfl : eb' = eb := Option.some.inj (hb'.symm.trans hb)
    exact ⟨k, hkb, ek, hk, hp, hr⟩
  | @tail c b h hcb ih =>
    intro eb hb
    obtain ⟨ec, eb', hc', hcn, hb', hbn, k, hkb, ek, hk, hp, hr⟩ := hcb
    obtain rfl : eb' = eb := Option.some.inj (hb'.symm.trans hb)
    rcases hr with rfl | hr
    · obtain rfl : ek = ec := Option.some.inj (hk.symm.trans hc')
      obtain ⟨l, hl, el, hel, hpl, hrl⟩ := ih ek hc'
      exact ⟨l, hl.trans hkb, el, hel, hpl.trans hp, hrl⟩
    · obtain ⟨ea, ha, han⟩ := transGen_issue h
      obtain ⟨l, hl, el, hel, hpl, hrl⟩ := hc.2 k a c ek ea ec hk hr hc' hcn ha han h
      exact ⟨l, hl.trans hkb, el, hel, hpl.trans hp, hrl⟩
private theorem deliveryAt_predecessor {R : Type*} [DecidableEq R]
    {tr : List (Event R)} (hc : CausalDelivery tr) {r : R} {e : Event R} {j u v : ℕ}
    (hj : tr[j]? = some e) (hu : deliveryAt tr r (e, j) = some u)
    (hv : Relation.TransGen (DirectlyBefore tr) v u) :
    ∃ k < j, ∃ ek : Event R, tr[k]? = some ek ∧ deliveryAt tr r (ek, k) = some v := by
  obtain ⟨hp, hr, issue, hi, hn⟩ := (deliveryAt_spec hj).mp hu
  obtain ⟨ev, he, hen⟩ := transGen_issue hv
  have key : ∃ k < j, ∃ ek : Event R, tr[k]? = some ek ∧ ek.proc = r ∧
      (k = v ∨ ek.recvFrom = some v) := by
    rcases hr with ⟨hr, rfl⟩ | hr
    · obtain ⟨k, hk, ek, he, hpr, hrr⟩ := issue_predecessor_delivery hc hv e hj
      exact ⟨k, hk, ek, he, hpr.trans hp, hrr⟩
    · obtain ⟨k, hk, ek, he, hpr, hrr⟩ := hc.2 j v u e ev issue hj hr hi hn he hen hv
      exact ⟨k, hk, ek, he, hpr.trans hp, hrr⟩
  obtain ⟨k, hk, ek, hek, hpk, hkr⟩ := key
  refine ⟨k, hk, ek, hek, (deliveryAt_spec hek).mpr ⟨hpk, ?_, ev, he, hen⟩⟩
  rcases hkr with rfl | hkr
  · obtain rfl : ek = ev := Option.some.inj (hek.symm.trans he)
    exact Or.inl ⟨hen, rfl⟩
  · exact Or.inr hkr
private theorem ready_causalList {R : Type*} {tr : List (Event R)} {xs : List ℕ}
    (hn : xs.Nodup)
    (hi : ∀ u ∈ xs, ∃ issue : Event R, tr[u]? = some issue ∧ issue.recvFrom = none)
    (hr : ∀ ys u zs, xs = ys ++ u :: zs →
      ∀ v, Relation.TransGen (DirectlyBefore tr) v u → v ∈ ys) : causalList tr xs := by
  refine ⟨hn, hi, ?_, ?_⟩
  · intro u hu v hv
    obtain ⟨ys, zs, he⟩ := List.mem_iff_append.mp hu
    exact he ▸ List.mem_append_left (u :: zs) (hr ys u zs he v hv)
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij hv
    have he : xs = xs.take i ++ xs[i] :: xs.drop (i + 1) := by
      have h := List.take_append_drop (i + 1) xs
      rw [List.take_succ_eq_append_getElem hi, List.append_assoc] at h
      simpa only [List.singleton_append] using h.symm
    obtain ⟨k, hk, heq⟩ := List.mem_take_iff_getElem.mp (hr _ _ _ he xs[j] hv)
    have hkj := hn.getElem_inj_iff.mp heq
    omega
private theorem replicaUpdates_issue {R : Type*} [DecidableEq R]
    {tr : List (Event R)} {r : R} {u : ℕ} (hu : u ∈ replicaUpdates tr r) :
    ∃ issue : Event R, tr[u]? = some issue ∧ issue.recvFrom = none := by
  obtain ⟨⟨e, j⟩, hm, hf⟩ := List.mem_filterMap.mp hu
  have hj := List.mk_mem_zipIdx_iff_getElem?.mp hm
  exact ((deliveryAt_spec hj).mp hf).2.2
private theorem replicaUpdates_ready {R : Type*} [DecidableEq R]
    {tr : List (Event R)} (hc : CausalDelivery tr) (r : R)
    (ys : List ℕ) (u : ℕ) (zs : List ℕ) (he : replicaUpdates tr r = ys ++ u :: zs) :
    ∀ v, Relation.TransGen (DirectlyBefore tr) v u → v ∈ ys := by
  change tr.zipIdx.filterMap (deliveryAt tr r) = ys ++ u :: zs at he
  obtain ⟨l₁, l₂, hz, h₁, h₂⟩ := List.filterMap_eq_append_iff.mp he
  obtain ⟨q₁, ⟨e, j⟩, q₂, hq, hnone, hf, htail⟩ := List.filterMap_eq_cons_iff.mp h₂
  have hz' : tr.zipIdx = (l₁ ++ q₁) ++ (e, j) :: q₂ := by
    rw [hz, hq, List.append_assoc]
  have hj : tr[j]? = some e := List.mk_mem_zipIdx_iff_getElem?.mp (by
    rw [hz']; simp)
  have hlen : (l₁ ++ q₁).length = j := by
    have h := List.getElem?_zipIdx (l := tr) (i := 0) (j := (l₁ ++ q₁).length)
    rw [hz', List.getElem?_append_right (Nat.le_refl _)] at h
    simp only [Nat.sub_self, List.getElem?_cons_zero, Nat.zero_add] at h
    have hs := (congrArg (fun x => x.map Prod.snd) h).symm
    simp at hs
    simpa only [List.length_append] using hs.2
  intro v hv
  obtain ⟨k, hk, ek, hek, hfk⟩ := deliveryAt_predecessor hc hj hf hv
  have hkm : (ek, k) ∈ l₁ ++ q₁ := by
    apply List.mem_iff_getElem?.mpr
    refine ⟨k, ?_⟩
    have h := List.getElem?_zipIdx (l := tr) (i := 0) (j := k)
    rw [hz', List.getElem?_append_left (by omega)] at h
    simpa [hek] using h
  rcases List.mem_append.mp hkm with hkm | hkm
  · rw [← h₁]
    exact List.mem_filterMap.mpr ⟨(ek, k), hkm, hfk⟩
  · simp [hnone (ek, k) hkm] at hfk
private theorem replicaUpdates_causalList {R : Type*} [DecidableEq R]
    {tr : List (Event R)} (hc : CausalDelivery tr) (r : R)
    (hn : (replicaUpdates tr r).Nodup) : causalList tr (replicaUpdates tr r) := by
  exact ready_causalList hn (fun _ hu => replicaUpdates_issue hu) (replicaUpdates_ready hc r)
private theorem prefix_lookup {R : Type*} {tr tr' : List (Event R)}
    (hp : tr.IsPrefix tr') {i : ℕ} {e : Event R} (hi : tr[i]? = some e) :
    tr'[i]? = some e := by
  obtain ⟨zs, rfl⟩ := hp
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).choose]
  exact hi
private theorem prefix_lookup_eq {R : Type*} {tr tr' : List (Event R)}
    (hp : tr.IsPrefix tr') {i : ℕ} (hi : i < tr.length) : tr'[i]? = tr[i]? := by
  obtain ⟨zs, rfl⟩ := hp
  exact List.getElem?_append_left hi
private theorem directlyBefore_of_prefix {R : Type*} {tr tr' : List (Event R)}
    (hp : tr.IsPrefix tr') (hw : WellFormed tr') {a b : ℕ}
    (hb : b < tr.length) (h : DirectlyBefore tr' a b) : DirectlyBefore tr a b := by
  have hab := h.lt hw
  obtain ⟨ea, eb, ha, han, hb', hbn, k, hk, ek, he, heq, hr⟩ := h
  exact ⟨ea, eb, (prefix_lookup_eq hp (hab.trans hb)).symm.trans ha, han,
    (prefix_lookup_eq hp hb).symm.trans hb', hbn, k, hk, ek,
    (prefix_lookup_eq hp (hk.trans hb)).symm.trans he, heq, hr⟩
private theorem transGen_of_prefix {R : Type*} {tr tr' : List (Event R)}
    (hp : tr.IsPrefix tr') (hw : WellFormed tr') {a b : ℕ}
    (h : Relation.TransGen (DirectlyBefore tr') a b) (hb : b < tr.length) :
    Relation.TransGen (DirectlyBefore tr) a b := by
  induction h with
  | single h => exact .single (directlyBefore_of_prefix hp hw hb h)
  | tail _ h ih => exact (ih ((h.lt hw).trans hb)).tail (directlyBefore_of_prefix hp hw hb h)
private theorem causalList_of_prefix {R : Type*} {tr tr' : List (Event R)}
    (hp : tr.IsPrefix tr') (hw : WellFormed tr') {xs : List ℕ} (h : causalList tr xs) :
    causalList tr' xs := by
  refine ⟨h.1, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨issue, hi, hn⟩ := h.2.1 u hu
    exact ⟨issue, prefix_lookup hp hi, hn⟩
  · intro u hu v hv
    obtain ⟨issue, hi, hn⟩ := h.2.1 u hu
    exact h.2.2.1 u hu v (transGen_of_prefix hp hw hv (List.getElem?_eq_some_iff.mp hi).choose)
  · apply List.Pairwise.imp_of_mem (p := h.2.2.2)
    intro a b ha hb hn hr
    obtain ⟨issue, hi, hni⟩ := h.2.1 a ha
    exact hn (transGen_of_prefix hp hw hr (List.getElem?_eq_some_iff.mp hi).choose)
private structure Reordering (R S : Type*) where
  events : List (Event R)
  initial : S
  effect : ℕ → S → S
  enabled : ℕ → S → Prop
  eqv : Setoid S
  wellFormed : WellFormed events
  compatible : ∀ u s s', eqv.r s s' → eqv.r (effect u s) (effect u s')
  enabledCompatible : ∀ u s s', eqv.r s s' → (enabled u s ↔ enabled u s')
  precondition : ∀ (xs : List ℕ) u (issue : Event R),
    validUpdatePrefix events initial effect enabled xs →
    events[u]? = some issue → issue.recvFrom = none → u ∉ xs →
    (∀ v, Relation.TransGen (DirectlyBefore events) v u → v ∈ xs) →
    enabled u (xs.foldl (fun s v => effect v s) initial)
  commute : ∀ a b (ea eb : Event R),
    events[a]? = some ea → ea.recvFrom = none →
    events[b]? = some eb → eb.recvFrom = none → a ≠ b →
    ¬Relation.TransGen (DirectlyBefore events) a b →
    ¬Relation.TransGen (DirectlyBefore events) b a →
    ∀ xs : List ℕ, validUpdatePrefix events initial effect enabled xs →
    a ∉ xs → b ∉ xs →
    enabled a (xs.foldl (fun s u => effect u s) initial) →
    enabled b (xs.foldl (fun s u => effect u s) initial) →
    eqv.r (effect b (effect a (xs.foldl (fun s u => effect u s) initial)))
      (effect a (effect b (xs.foldl (fun s u => effect u s) initial)))
private def Reordering.fold {R S : Type*} (M : Reordering R S) (xs : List ℕ) : S :=
  xs.foldl (fun s u => M.effect u s) M.initial
private theorem Reordering.valid {R S : Type*} (M : Reordering R S)
    {xs : List ℕ} (h : causalList M.events xs) :
    validUpdatePrefix M.events M.initial M.effect M.enabled xs :=
  causalList_valid M.initial M.effect M.enabled M.wellFormed M.precondition xs h
private theorem Reordering.swap {R S : Type*} (M : Reordering R S)
    {ps zs : List ℕ} {a b : ℕ} (h : causalList M.events (ps ++ a :: b :: zs))
    (hab : ¬Relation.TransGen (DirectlyBefore M.events) a b) :
    M.eqv.r (M.fold (ps ++ a :: b :: zs)) (M.fold (ps ++ b :: a :: zs)) := by
  have hs := causalList_swap h hab
  have hp := M.valid (causalList_prefix h)
  obtain ⟨ea, ha, han⟩ := h.2.1 a (by simp)
  obtain ⟨eb, hb, hbn⟩ := h.2.1 b (by simp)
  have hnd := h.1
  simp only [List.nodup_append, List.nodup_cons] at hnd
  have hfa : a ∉ ps := fun hm => hnd.2.2 a hm a (by simp) rfl
  have hfb : b ∉ ps := fun hm => hnd.2.2 b hm b (by simp) rfl
  have hne : a ≠ b := fun he => hnd.2.1.1 (by simp [he])
  have hba := (List.pairwise_cons.mp (List.pairwise_append.mp h.2.2.2).2.1).1 b (by simp)
  have hena := M.precondition ps a ea hp ha han hfa (causalList_predecessors M.wellFormed h)
  have henb := M.precondition ps b eb hp hb hbn hfb (causalList_predecessors M.wellFormed hs)
  have hc := M.commute a b ea eb ha han hb hbn hne hab hba ps hp hfa hfb hena henb
  simpa only [Reordering.fold, List.foldl_append, List.foldl_cons] using
    foldl_compatible M.eqv M.effect M.compatible zs hc
private theorem Reordering.insert {R S : Type*} (M : Reordering R S)
    (a : ℕ) (xs : List ℕ) (ps : List ℕ)
    (h : causalList M.events (ps ++ a :: xs)) :
    causalList M.events (ps ++ xs.orderedInsert (· ≤ ·) a) ∧
      M.eqv.r (M.fold (ps ++ a :: xs)) (M.fold (ps ++ xs.orderedInsert (· ≤ ·) a)) := by
  induction xs generalizing ps with
  | nil => simpa only [List.orderedInsert_nil] using And.intro h (M.eqv.refl _)
  | cons b xs ih =>
    by_cases hab : a ≤ b
    · simpa only [List.orderedInsert_cons, ite_eq_left hab] using And.intro h (M.eqv.refl _)
    · have hnc : ¬Relation.TransGen (DirectlyBefore M.events) a b := by
        intro hr
        have := lt_of_transGen_directlyBefore M.wellFormed hr
        omega
      have hs := causalList_swap h hnc
      have hi := ih (ps ++ [b]) (by
        simpa only [List.append_assoc, List.singleton_append] using hs)
      refine ⟨?_, M.eqv.trans (M.swap h hnc) ?_⟩
      · simpa only [List.append_assoc, List.singleton_append,
          List.orderedInsert_cons, ite_eq_right hab] using hi.1
      · simpa only [List.append_assoc, List.singleton_append,
          List.orderedInsert_cons, ite_eq_right hab] using hi.2
private theorem Reordering.sort {R S : Type*} (M : Reordering R S)
    (xs ps : List ℕ) (h : causalList M.events (ps ++ xs)) :
    causalList M.events (ps ++ xs.insertionSort (· ≤ ·)) ∧
      M.eqv.r (M.fold (ps ++ xs)) (M.fold (ps ++ xs.insertionSort (· ≤ ·))) := by
  induction xs generalizing ps with
  | nil => simpa only [List.insertionSort_nil] using And.intro h (M.eqv.refl _)
  | cons a xs ih =>
    have hi := ih (ps ++ [a]) (by
      simpa only [List.append_assoc, List.singleton_append] using h)
    have hins := M.insert a (xs.insertionSort (· ≤ ·)) ps (by
      simpa only [List.append_assoc, List.singleton_append] using hi.1)
    rw [List.insertionSort_cons]
    refine ⟨hins.1, M.eqv.trans ?_ hins.2⟩
    simpa only [List.append_assoc, List.singleton_append] using hi.2
private theorem Reordering.converges {R S : Type*} (M : Reordering R S)
    (xs ys : List ℕ) (hx : causalList M.events xs) (hy : causalList M.events ys)
    (he : ∀ u, u ∈ xs ↔ u ∈ ys) :
    M.eqv.r (M.fold xs) (M.fold ys) ∧
      ∀ u, M.enabled u (M.fold xs) ↔ M.enabled u (M.fold ys) := by
  have hp : xs.Perm ys := List.perm_of_nodup_nodup_toFinset_eq hx.1 hy.1 (by
    ext u; simpa using he u)
  have hsort : xs.insertionSort (· ≤ ·) = ys.insertionSort (· ≤ ·) :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => Nat.le_antisymm h₁ h₂)
      (List.pairwise_insertionSort (· ≤ ·) xs) (List.pairwise_insertionSort (· ≤ ·) ys)
      ((List.perm_insertionSort (· ≤ ·) xs).trans (hp.trans
        (List.perm_insertionSort (· ≤ ·) ys).symm))
  have hx' := (M.sort xs [] (by simpa using hx)).2
  have hy' := (M.sort ys [] (by simpa using hy)).2
  simp only [List.nil_append] at hx' hy'
  rw [hsort] at hx'
  have hc := M.eqv.trans hx' (M.eqv.symm hy')
  exact ⟨hc, fun u => M.enabledCompatible u _ _ hc⟩

/-- **Convergence of operation-based CRDTs.** An operation-based replicated object with a common
initial state, exactly-once eventual delivery to every replica, causal delivery, terminating
methods, and satisfied delivery preconditions satisfies strong eventual consistency if concurrent
updates commute on reachable states where both are enabled and preserve each other's enabledness.

Growing finite event prefixes represent the history. An issue's position identifies its update
occurrence; issuing applies it locally, and receipts naming non-issues carry no update. Replica
states are folds of their chronological update lists, whose sets are the history's delivered sets.
Effectors are total extensions of their enabled behavior. Both effectors and enabledness respect the
chosen state equivalence, so equivalent states support the same subsequent updates. Commutation is
required only after a `validUpdatePrefix` excluding the two pending occurrences, where both
preconditions hold. These prefixes range over all causally valid enabled reorderings, including
intermediate prefixes, rather than just the observed replica lists. Commutation also preserves both
preconditions. After any valid update prefix, an unapplied issued occurrence is enabled if all its
causal predecessors are present.

Strong convergence compares correct replicas at independently chosen observation ticks: equal
delivered-update sets imply equivalent states immediately. Termination concerns every started
method.

Trace formulation after Shapiro, Preguiça, Baquero and Zawirski, *Conflict-free Replicated Data
Types*, SSS 2011, §2.4, Theorem 2 (RR-7687 v2, Theorem 2.2). This formulation assumes eventual
delivery even to replicas not designated correct; the source's liveness argument requires delivery
to correct recipients. -/
public theorem strongEventualConsistency_of_concurrent_commute
    {Replica State : Type*} [DecidableEq Replica]
    (H : History Replica ℕ State) (stateEq : Setoid State)
    (tr : ℕ → List (Event Replica)) (initial : State)
    (applyUpdate : ℕ → State → State) (enabled : ℕ → State → Prop)
    (hempty : tr 0 = [])
    (hprefix : ∀ t t', t ≤ t' → (tr t).IsPrefix (tr t'))
    (hcausal : ∀ t, CausalDelivery (tr t))
    (hcommon : ∀ r, H.states 0 r = initial)
    (hdelivered : ∀ r t u,
      u ∈ H.delivered r t ↔ u ∈ replicaUpdates (tr t) r)
    (hstates : ∀ r t, H.states t r =
      (replicaUpdates (tr t) r).foldl (fun s u => applyUpdate u s) (H.states 0 r))
    (honce : ∀ r t, (replicaUpdates (tr t) r).Nodup)
    (hcomplete : ∀ t u (issue : Event Replica),
      (tr t)[u]? = some issue → issue.recvFrom = none →
      ∀ r, ∃ t' ≥ t, u ∈ H.delivered r t')
    (hterminate : Termination H)
    (hcompatible : ∀ u s s', stateEq.r s s' →
      stateEq.r (applyUpdate u s) (applyUpdate u s'))
    (henabled_compatible : ∀ u s s', stateEq.r s s' → (enabled u s ↔ enabled u s'))
    (hcommute : ∀ t a b (ea eb : Event Replica),
      (tr t)[a]? = some ea → ea.recvFrom = none →
      (tr t)[b]? = some eb → eb.recvFrom = none → a ≠ b →
      ¬Relation.TransGen (DirectlyBefore (tr t)) a b →
      ¬Relation.TransGen (DirectlyBefore (tr t)) b a →
      ∀ xs : List ℕ, validUpdatePrefix (tr t) initial applyUpdate enabled xs →
      a ∉ xs → b ∉ xs →
      let s := xs.foldl (fun s u => applyUpdate u s) initial
      enabled a s → enabled b s →
        enabled a (applyUpdate b s) ∧ enabled b (applyUpdate a s) ∧
          stateEq.r (applyUpdate b (applyUpdate a s)) (applyUpdate a (applyUpdate b s)))
    (hprecondition : ∀ t (xs : List ℕ) u (issue : Event Replica),
      validUpdatePrefix (tr t) initial applyUpdate enabled xs →
      (tr t)[u]? = some issue → issue.recvFrom = none → u ∉ xs →
      (∀ v, Relation.TransGen (DirectlyBefore (tr t)) v u → v ∈ xs) →
      enabled u (xs.foldl (fun s v => applyUpdate v s) initial)) :
    StrongEventualConsistency H stateEq
    := by
  refine ⟨?_, ?_, hterminate⟩
  · intro i j hi hj t u hu
    by_cases ht : t = 0
    · subst t
      have hm := (hdelivered i 0 u).mp hu
      simp [hempty, replicaUpdates] at hm
    · obtain ⟨issue, hiss, hn⟩ := replicaUpdates_issue ((hdelivered i t u).mp hu)
      exact hcomplete t u issue hiss hn j
  · intro i j hi hj t t' he
    let T := max t t'
    let M : Reordering Replica State := {
      events := tr T
      initial := initial
      effect := applyUpdate
      enabled := enabled
      eqv := stateEq
      wellFormed := (hcausal T).1
      compatible := hcompatible
      enabledCompatible := henabled_compatible
      precondition := hprecondition T
      commute := fun a b ea eb ha han hb hbn hab hnab hnba xs hx hax hbx hena henb =>
        (hcommute T a b ea eb ha han hb hbn hab hnab hnba xs hx hax hbx hena henb).2.2 }
    have hx : causalList (tr T) (replicaUpdates (tr t) i) :=
      causalList_of_prefix (hprefix t T (Nat.le_max_left t t')) (hcausal T).1
        (replicaUpdates_causalList (hcausal t) i (honce i t))
    have hy : causalList (tr T) (replicaUpdates (tr t') j) :=
      causalList_of_prefix (hprefix t' T (Nat.le_max_right t t')) (hcausal T).1
        (replicaUpdates_causalList (hcausal t') j (honce j t'))
    have hm : ∀ u, u ∈ replicaUpdates (tr t) i ↔ u ∈ replicaUpdates (tr t') j := by
      intro u
      rw [← hdelivered, ← hdelivered, he]
    rw [hstates i t, hstates j t', hcommon i, hcommon j]
    exact (M.converges (replicaUpdates (tr t) i) (replicaUpdates (tr t') j) hx hy hm).1

end Cslib.Distributed.Replication
