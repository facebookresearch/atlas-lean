/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSets
import all MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqAvoidGFNinePatterns
import all MathlibExt.Combinatorics.Enumerative.InversionSequenceWilf201210
import Mathlib.Data.List.GetD
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Swapping 201 and 210 among eight forbidden triples

Cut an inversion sequence at its last tight position (an entry equal to its index).
The earlier entries form a weakly increasing Motzkin prefix. If the tight entry
repeats, a shorter avoider follows; otherwise an ordered subset of a single gap
completes the word. Only the direction of this last subset depends on the pattern.

Source: Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*,
INTEGERS 24 (2024), A76, Theorem 17, pp. 94–95,
<https://math.colgate.edu/~integers/y76/y76.pdf#page=94>.
-/

namespace MetaMathlibExt
namespace EightPatternPair
open invSeqAvoidGF_nine_patterns invSeq_wilf_010_100_101_120_201_210 Finset PowerSeries

private abbrev pats (asc : Bool) : Set (Fin 3 → ℕ) :=
  {![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 0, 2], ![1, 1, 0], ![1, 2, 0],
      if asc then ![2, 1, 0] else ![2, 0, 1]}
private abbrev Rel (asc : Bool) (a b c : ℕ) :=
    a ≤ b ∧ a < c ∨ b < a ∧ c < a ∧ (if asc then b < c else c < b)
private abbrev Ad (asc : Bool) (l : List ℕ) := l.Triplewise (Rel asc) ∧ Bounded 0 l
private abbrev All (asc : Bool) := {l : List ℕ // Ad asc l}
private abbrev Prefix := {r : List ℕ // ValidR r}

private lemma rel_iff (asc : Bool) (a b c : ℕ) :
    Rel asc a b c ↔ ∀ p ∈ pats asc, ¬ SameOrder a b c p := by
  have h000 : SameOrder a b c ![0, 0, 0] ↔ a = b ∧ b = c := by
    change InvSeqPatternSameOrder a b c _ ↔ _; simp [invSeqPatternSameOrder_iff]; omega
  have h010 : SameOrder a b c ![0, 1, 0] ↔ a = c ∧ a < b := by
    change InvSeqPatternSameOrder a b c _ ↔ _; simp [invSeqPatternSameOrder_iff]; omega
  have h100 : SameOrder a b c ![1, 0, 0] ↔ b = c ∧ b < a := by
    change InvSeqPatternSameOrder a b c _ ↔ _; simp [invSeqPatternSameOrder_iff]; omega
  have h101 : SameOrder a b c ![1, 0, 1] ↔ a = c ∧ b < a := by
    change InvSeqPatternSameOrder a b c _ ↔ _; simp [invSeqPatternSameOrder_iff]; omega
  have h102 : SameOrder a b c ![1, 0, 2] ↔ b < a ∧ a < c := by
    change InvSeqPatternSameOrder a b c _ ↔ _; simp [invSeqPatternSameOrder_iff]; omega
  have h110 : SameOrder a b c ![1, 1, 0] ↔ a = b ∧ c < a := by
    change InvSeqPatternSameOrder a b c _ ↔ _; simp [invSeqPatternSameOrder_iff]; omega
  have h120 : SameOrder a b c ![1, 2, 0] ↔ a < b ∧ c < a := by
    change InvSeqPatternSameOrder a b c _ ↔ _; simp [invSeqPatternSameOrder_iff]; omega
  have h201 : SameOrder a b c ![2, 0, 1] ↔ b < c ∧ c < a := by
    change InvSeqPatternSameOrder a b c _ ↔ _; simp [invSeqPatternSameOrder_iff]; omega
  have h210 : SameOrder a b c ![2, 1, 0] ↔ c < b ∧ b < a := by
    change InvSeqPatternSameOrder a b c _ ↔ _; simp [invSeqPatternSameOrder_iff]; omega
  cases asc <;> simp only [pats, Rel, Bool.false_eq_true, ite_true, ite_false,
    Set.forall_mem_insert,
    Set.forall_mem_singleton, h000, h010, h100, h101, h102, h110, h120, h201, h210] <;> omega

private lemma mono_prefix {asc : Bool} {p : List ℕ} (bound : Bounded 0 p)
    (m : p.Pairwise (· ≤ ·)) (t : p.Triplewise (Rel asc)) : ValidR p.reverse := by
  rw [validR_iff]; simp only [List.length_reverse, List.getElem_reverse]
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · have := bound (p.length - 1 - j) (by omega); omega
  · apply List.pairwise_iff_getElem.mp m; omega
  · let i := p.length - 1 - (j + 2)
    have a := List.triplewise_iff_getElem.mp t i (i + 1) (i + 2) (by omega) (by omega)
        (by dsimp [i]; omega)
    have b := List.pairwise_iff_getElem.mp m i (i + 1) (by omega) (by omega) (by omega)
    have lt : p[i] < p[i + 2] := by
      rcases a with a | a
      · exact a.2
      · omega
    simpa only [show i + 2 = p.length - 1 - j by dsimp [i]; omega] using lt

private lemma prefix_props (r : Prefix) :
    Bounded 0 r.val.reverse ∧ r.val.reverse.Pairwise (· ≤ ·) ∧
        r.val.reverse.Triplewise (fun a b c => a ≤ b ∧ a < c) := by
  obtain ⟨bd, adj, skip⟩ := validR_iff.mp r.prop
  let g (i : ℕ) := r.val.getD i 0
  have step (j) (h : j + 1 < r.val.length) : g (j + 1) ≤ g j := by
    simpa only [g, List.getD_eq_getElem _ _ h,
        List.getD_eq_getElem r.val 0 (by omega : j < r.val.length)] using adj j h
  have mono' (i j : ℕ) (le : i ≤ j) (lt : j < r.val.length) : g j ≤ g i := by
    induction j with
    | zero => have e : i = 0 := by omega
              subst i; rfl
    | succ j ih => rcases lt_or_eq_of_le le with h | rfl
                   · exact (step j lt).trans (ih (by omega) (by omega))
                   · rfl
  have mono (i j : ℕ) (le : i ≤ j) (lt : j < r.val.length) :
      r.val[j]'lt ≤ r.val[i]'(le.trans_lt lt) := by
    simpa only [g, List.getD_eq_getElem _ _ lt,
        List.getD_eq_getElem r.val 0 (by omega : i < r.val.length)] using mono' i j le lt
  simp only [Bounded, List.pairwise_iff_getElem, List.triplewise_iff_getElem,
    List.length_reverse, List.getElem_reverse, zero_add]
  refine ⟨fun i hi => ?_, fun i j hi hj ij => mono _ _ (by omega) (by omega),
      fun i j k ij jk hk => ⟨mono _ _ (by omega) (by omega), ?_⟩⟩
  · have := bd (r.val.length - 1 - i) (by omega); omega
  · let a := r.val.length - 1 - k; let b := r.val.length - 1 - i
    exact (mono (a + 2) b (by dsimp [a, b]; omega) (by dsimp [b]; omega)).trans_lt
        (skip a (by dsimp [a]; omega))

private def lower (r : List ℕ) : ℕ := match r with | [] => 0 | a :: _ => a + 1
private lemma below_lower (r : Prefix) {u} (hu : u ∈ r.val.reverse) : u < lower r.val := by
  obtain ⟨r, vr⟩ := r; rw [List.mem_reverse] at hu
  cases r with
  | nil => simp at hu
  | cons a r =>
    have h := (List.pairwise_reverse.mp (prefix_props ⟨a :: r, vr⟩).2.1)
    change (a :: r).Pairwise (fun x y => y ≤ x) at h
    rcases List.mem_cons.mp hu with rfl | mem
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_le ((List.pairwise_cons.mp h).1 _ mem)

private abbrev tailList (asc : Bool) (s : Finset ℕ) := if asc then s.sort else s.sort.reverse
private lemma tail_mem (asc) (s : Finset ℕ) : ∀ v, v ∈ tailList asc s ↔ v ∈ s := by
  cases asc <;> simp [tailList]
private lemma tail_length (asc) (s : Finset ℕ) : (tailList asc s).length = s.card := by
  cases asc <;> simp [tailList]
private lemma tail_order (asc) (s : Finset ℕ) :
    (tailList asc s).Pairwise (fun x y => if asc then x < y else y < x) := by
  cases asc <;> simp only [tailList, Bool.false_eq_true, ite_false, ite_true,
    List.pairwise_reverse] <;> exact s.sortedLT_sort.pairwise
private lemma tail_recover {asc} {l : List ℕ}
    (h : l.Pairwise (fun x y => if asc then x < y else y < x)) :
    tailList asc l.toFinset = l := by
  cases asc
  · have hr : l.reverse.Pairwise (· < ·) := List.pairwise_reverse.mpr h
    have hs := (List.toFinset_sort (· ≤ ·) (List.Pairwise.nodup hr)).mpr (hr.imp fun a => a.le)
    simpa [tailList] using congrArg List.reverse hs
  · change l.Pairwise (· < ·) at h
    exact (List.toFinset_sort (· ≤ ·) (List.Pairwise.nodup h)).mpr (h.imp fun a => a.le)

private abbrev Terminal := Σ r : Prefix, {s : Finset ℕ // s ⊆ Ico (lower r.val) r.val.length}
private def endWord (asc) (v : Terminal) :=
    v.1.val.reverse ++ v.1.val.length :: tailList asc v.2.val
private def join (r : Prefix) (l : List ℕ) :=
    r.val.reverse ++ r.val.length :: r.val.length :: l.map (· + (r.val.length + 1))

private lemma split_triples {asc} {p q : List ℕ} (pt : p.Triplewise (fun a b c => a ≤ b ∧ a < c))
    (pm : p.Pairwise (· ≤ ·))
    (qt : q.Triplewise (Rel asc)) (apart : ∀ x ∈ p, ∀ y ∈ q, x < y) :
        (p ++ q).Triplewise (Rel asc) := by
  refine List.triplewise_append.mpr ⟨pt.imp (fun h => Or.inl h), qt, ?_, ?_⟩
  · intro x hx; apply List.pairwise_of_forall_mem_list; intro a ha b hb
    exact .inl ⟨(apart _ hx _ ha).le, apart _ hx _ hb⟩
  · intro z hz; apply pm.imp_of_mem; intro x y hx hy xy; exact .inl ⟨xy, apart x hx z hz⟩

private lemma valid_terminal (asc) (v : Terminal) : Ad asc (endWord asc v) := by
  obtain ⟨r, ⟨s, sub⟩⟩ := v; obtain ⟨bd, mon, tri⟩ := prefix_props r
  have mem (x) (h : x ∈ tailList asc s) := mem_Ico.mp (sub ((tail_mem asc s x).mp h))
  have alt := tail_order asc s
  change Ad asc (r.val.reverse ++ r.val.length :: tailList asc s)
  refine ⟨split_triples tri mon (List.triplewise_cons.mpr ⟨?_, ?_⟩) ?_, ?_⟩
  · apply alt.imp_of_mem; intro x y hx hy h; exact .inr ⟨(mem x hx).2, (mem y hy).2, h⟩
  · rw [List.triplewise_iff_getElem]; intro i j k ij jk hk
    have a := List.pairwise_iff_getElem.mp alt i j (by omega) (by omega) ij
    have b := List.pairwise_iff_getElem.mp alt j k (by omega) hk jk
    cases asc <;> simp only [Bool.false_eq_true, ite_false, ite_true] at *
    all_goals (unfold Rel; simp; omega)
  · intro x hx y hy; rcases List.mem_cons.mp hy with rfl | hy
    · exact lt_length_of_mem r.prop x (List.mem_reverse.mp hx)
    · exact (below_lower r hx).trans_le (mem y hy).1
  · apply bounded_append.mpr ⟨bd, ?_⟩; intro i hi
    cases i with
    | zero => simp
    | succ i =>
      exact (mem _ (List.getElem_mem (by simpa using hi))).2.le.trans (by simp)

private lemma valid_join {asc} (r : Prefix) {l : List ℕ} (h : Ad asc l) : Ad asc (join r l) := by
  let p := (r.val.length :: r.val.length :: r.val).reverse
  have vr := validR_pp (p := r.val.length) (t := r.val) (mem_V.mpr ⟨rfl, r.prop⟩)
  have ⟨bd, mon, pt⟩ := prefix_props ⟨_, vr⟩
  change Bounded 0 p at bd; change p.Pairwise _ at mon; change p.Triplewise _ at pt
  let f := fun x : ℕ => x + (r.val.length + 1)
  have eq : join r l = p ++ l.map f := by simp [p, f, join, List.append_assoc]
  rw [eq]
  refine ⟨split_triples pt mon (List.triplewise_map.mpr ?_) ?_, ?_⟩
  · exact h.1.imp fun h => by simpa [Rel, f] using h
  · intro x hx y hy; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy
    have le : x ≤ r.val.length := by
      simp only [p, List.mem_reverse, List.mem_cons] at hx
      rcases hx with e | e | hx
      · exact e.le
      · exact e.le
      · exact (lt_length_of_mem r.prop _ hx).le
    dsimp [f]; omega
  · apply bounded_append.mpr ⟨bd, ?_⟩; intro i hi
    have := h.2 i (by simpa using hi); simp [f, p] at *; omega

private lemma split_tight (w : List ℕ) (bd : Bounded 0 w) (ne : w ≠ []) :
    ∃ p t, w = p ++ p.length :: t ∧ Bounded p.length t := by
  induction w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton w a ih =>
    obtain ⟨b, ba⟩ := bounded_append.mp bd
    have le : a ≤ w.length := by simpa using ba 0 (by simp)
    by_cases eqn : a = w.length
    · exact ⟨w, [], by simp [eqn], by simp [Bounded]⟩
    · have wn : w ≠ [] := by rintro rfl; simp_all
      obtain ⟨p, t, cut, lt⟩ := ih b wn
      refine ⟨p, t ++ [a], by simp [cut, List.append_assoc], bounded_append.mpr ⟨lt, ?_⟩⟩
      intro i hi; have iz : i = 0 := by simpa using hi
      subst i; simp; have len := congrArg List.length cut; simp at len; omega

private lemma last_cut (p t : List ℕ) (h : Bounded p.length t) :
    lastTight (p ++ p.length :: t).reverse = p.length := by
  induction t using List.reverseRecOn with
  | nil => simp [lastTight]
  | append_singleton t a ih =>
    obtain ⟨bt, ba⟩ := bounded_append.mp h
    have le : a ≤ p.length + t.length := by simpa using ba 0 (by simp)
    rw [show p ++ p.length :: (t ++ [a]) = (p ++ p.length :: t) ++ [a] by simp [List.append_assoc],
      List.reverse_append]
    change (if a = (p ++ p.length :: t).reverse.length then _ else _) = _
    rw [ite_eq_right (by simp; omega)]; exact ih bt

private abbrev Node (asc : Bool) := Unit ⊕ (Terminal ⊕ (Prefix × All asc))
private def writeNode (asc) : Node asc → All asc
  | .inl _ => ⟨[], by simp [Ad, Bounded]⟩
  | .inr (.inl v) => ⟨endWord asc v, valid_terminal _ _⟩
  | .inr (.inr (r, w)) => ⟨join r w.val, valid_join r w.prop⟩

private lemma write_surj (asc) : Function.Surjective (writeNode asc) := by
  rintro ⟨w, tr, bd⟩; by_cases emp : w=[]
  · exact ⟨.inl (), Subtype.ext emp.symm⟩
  obtain ⟨p, t, cut, below⟩ := split_tight w bd emp; subst w
  obtain ⟨b0, _⟩ := bounded_append.mp bd
  obtain ⟨pt, tt, across, pm⟩ := List.triplewise_append.mp tr
  have small (x) (hx : x ∈ p) : x < p.length := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx; have b := b0 i hi; omega
  have mon : p.Pairwise (· ≤ ·) := (pm p.length (by simp)).imp_of_mem (by
    intro x y hx hy h; rcases h with h | h
    · exact h.1
    · have := small x hx; omega)
  let r : Prefix := ⟨p.reverse, mono_prefix b0 mon pt⟩
  have rp : r.val.reverse = p := List.reverse_reverse _
  have rl : r.val.length = p.length := List.length_reverse
  have hd := (List.triplewise_cons.mp tt).1
  have bridge (x) (hx : x ∈ p) (z) (hz : z ∈ t) : x < z := by
    have R := (List.pairwise_cons.mp (across x hx)).1 z hz; rcases R with h | h
    · exact h.2
    · have := small x hx; omega
  by_cases dup : t.head? = some p.length
  · obtain ⟨s, eqn⟩ := List.head?_eq_some_iff.mp dup; subst t
    have greater (x) (hx : x∈s) : p.length < x := by
      have h := (List.pairwise_cons.mp hd).1 x hx; rcases h with h | h
      · exact h.2
      · omega
    let l := s.map (· - (p.length + 1))
    have back : l.map (· + (p.length + 1)) = s := by
      dsimp [l]; rw [List.map_map]
      calc _ = s.map id := List.map_congr_left (fun x hx => by dsimp; have := greater x hx; omega)
           _ = _ := List.map_id s
    have st := (List.triplewise_cons.mp (List.triplewise_cons.mp tt).2).2
    have good : Ad asc l := by
      constructor
      · rw [← back, List.triplewise_map] at st
        simpa only [Rel, Nat.add_le_add_iff_right, Nat.add_lt_add_iff_right] using st
      · intro i hi; have li : i < s.length := by simpa [l] using hi
        have b := below (i + 1) (by simp; omega); simp only [List.getElem_cons_succ] at b
        simp only [l, List.getElem_map, zero_add]; omega
    refine ⟨.inr (.inr (r, ⟨l, good⟩)), Subtype.ext ?_⟩; simp only [writeNode, join, rp, rl, back]
  · have low (x) (hx : x∈t) : x < p.length := by
      cases t with
      | nil => contradiction
      | cons a s =>
        have ha := below 0 (by simp); simp only [List.getElem_cons_zero, Nat.add_zero] at ha
        have ne : a ≠ p.length := by simpa using dup
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · have h := (List.pairwise_cons.mp hd).1 x hx; rcases h with h | h <;> omega
    have ord : t.Pairwise (fun x y => if asc then x < y else y < x) := hd.imp_of_mem (by
      intro x y hx hy h; have := low x hx; rcases h with h | h
      · omega
      · exact h.2.2)
    have sub : t.toFinset ⊆ Ico (lower r.val) r.val.length := by
      intro x hx; have mem := List.mem_toFinset.mp hx; refine mem_Ico.mpr ⟨?_, rl ▸ low x mem⟩
      have base (a) (ha : a∈r.val) := bridge a (rp ▸ List.mem_reverse.mpr ha) x mem
      cases eq : r.val with
      | nil => exact Nat.zero_le _
      | cons b s => exact base b (by rw [eq]; simp)
    refine ⟨.inr (.inl ⟨r, ⟨t.toFinset, sub⟩⟩), Subtype.ext ?_⟩
    simp only [writeNode, endWord, rp, rl, tail_recover ord]

-- The cut is intrinsic: its index is the final tight index. The remaining
-- letters then distinguish a repeated maximum from a terminal monotone subset.
private lemma write_inj (asc) : Function.Injective (writeNode asc) := by
  have cut_eq {p q s t : List ℕ} (hs : Bounded p.length s) (ht : Bounded q.length t)
      (eqn : p ++ p.length :: s = q ++ q.length :: t) : p = q ∧ s = t := by
    have len := (last_cut p s hs).symm.trans
        ((congrArg (fun w : List ℕ => lastTight w.reverse) eqn).trans (last_cut q t ht))
    obtain ⟨rfl, e⟩ := List.append_inj eqn len; exact ⟨rfl, (List.cons.inj e).2⟩
  have ts (v : Terminal) : Bounded v.1.val.reverse.length (tailList asc v.2.val) := by
    intro i hi; have := (mem_Ico.mp (v.2.prop ((tail_mem ..).mp (List.getElem_mem hi)))).2
    simp only [List.length_reverse]; omega
  have js (r : Prefix) (v : All asc) :
      Bounded r.val.reverse.length (r.val.length :: v.val.map (· + (r.val.length + 1))) := by
    intro i hi; cases i with
    | zero => simp
    | succ i => have b := v.prop.2 i (by simpa using hi); simp at *; omega
  have different (v : Terminal) (r : Prefix) (w : All asc) : endWord asc v ≠ join r w.val := by
    intro e; obtain ⟨rp, tail⟩ := cut_eq (ts v) (js r w)
        (by simpa only [endWord, join, List.length_reverse] using e)
    have le := congrArg List.length rp; simp only [List.length_reverse] at le
    have bad : r.val.length ∈ tailList asc v.2.val := tail ▸ List.mem_cons_self
    have := (mem_Ico.mp (v.2.prop ((tail_mem ..).mp bad))).2; omega
  intro a b eqn; have e := congrArg Subtype.val eqn
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · cases b <;> simp [writeNode, join, endWord] at e
  · cases a <;> simp [writeNode, join, endWord] at e
  · rcases a with a | ⟨r, w⟩ <;> rcases b with b | ⟨s, v⟩
    · obtain ⟨rp, st⟩ := cut_eq (ts a) (ts b)
        (by simpa only [writeNode, endWord, List.length_reverse] using e)
      obtain ⟨r, ⟨m, hm⟩⟩ := a; obtain ⟨s, ⟨l, hl⟩⟩ := b
      have rs : r = s := Subtype.ext (List.reverse_injective rp); subst s
      change tailList asc m = tailList asc l at st
      have eq : m = l := by ext i; rw [← tail_mem asc m i, ← tail_mem asc l i, st]
      subst l; rfl
    · exact (different a s v e).elim
    · exact (different b r w e.symm).elim
    · obtain ⟨rp, st⟩ := cut_eq (js r w) (js s v)
        (by simpa only [writeNode, join, List.length_reverse] using e)
      have rs : r = s := Subtype.ext (List.reverse_injective rp); subst s
      have wv : w = v :=
          Subtype.ext (List.map_injective_iff.mpr (add_left_injective _) (List.cons.inj st).2)
      subst v; rfl

private noncomputable def nodeEquiv (asc) : Node asc ≃ All asc :=
    Equiv.ofBijective (writeNode asc) ⟨write_inj asc, write_surj asc⟩

-- The Motzkin prefixes split at the same tight position, but have no descending
-- tail. The third constructor is exactly the existing two-prefix gluing operation.
private abbrev PreNode := Unit ⊕ (Prefix ⊕ (Prefix × Prefix))
private def writePre : PreNode → Prefix
  | .inl _ => ⟨[], trivial⟩
  | .inr (.inl r) => ⟨r.val.length :: r.val, r.prop, lo_le r.prop, le_rfl⟩
  | .inr (.inr (r, s)) => ⟨glue r.val.length s.val r.val,
      validR_glue s.prop (mem_V.mpr ⟨rfl, r.prop⟩)⟩

private noncomputable def preEquiv : PreNode ≃ Prefix := Equiv.ofBijective writePre ⟨by
  intro a b same; have e := congrArg Subtype.val same
  have gj (r s : Prefix) : glue r.val.length s.val r.val ≠ [] := by simp [glue]
  have dis (r t s : Prefix) : r.val.length :: r.val ≠ glue t.val.length s.val t.val := by
    intro eqn; have k := lastTight_glue (t := t.val) s.prop rfl
    rw [← eqn] at k; simp [lastTight] at k
    have len := congrArg List.length eqn; rw [length_glue] at len; simp at len; omega
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · rcases b with r | ⟨r, s⟩
    · exact (List.cons_ne_nil _ _ e.symm).elim
    · exact (gj r s e.symm).elim
  · rcases a with r | ⟨r, s⟩
    · exact (List.cons_ne_nil _ _ e).elim
    · exact (gj r s e).elim
  · rcases a with r | ⟨r, s⟩ <;> rcases b with t | ⟨t, v⟩
    · have h : r = t := Subtype.ext (List.cons.inj e).2; subst t; rfl
    · exact (dis r t v e).elim
    · exact (dis t r s e.symm).elim
    · obtain ⟨_, sv, rt⟩ := glue_inj s.prop v.prop rfl rfl e
      have a : r = t := Subtype.ext rt; have b : s = v := Subtype.ext sv; subst_vars; rfl,
  by
    rintro ⟨w, hw⟩; cases hn : w.length with
    | zero => exact ⟨.inl (), Subtype.ext (List.length_eq_zero_iff.mp hn).symm⟩
    | succ n =>
      cases n with
      | zero =>
        cases w with
        | nil => contradiction
        | cons b t => have z : t=[] := List.length_eq_zero_iff.mp (by simpa using hn); subst t
                      have zero := hw.2.2; simp only [List.length_nil, Nat.le_zero] at zero
                      subst b; exact ⟨.inr (.inl ⟨[], trivial⟩), rfl⟩
      | succ m =>
        rcases decompose m (mem_V.mpr ⟨hn, hw⟩) with ⟨q, hq, rfl⟩ | ⟨p, _, s, hs, t, ht, rfl⟩
        · exact ⟨.inr (.inl ⟨q, (mem_V.mp hq).2⟩),
            Subtype.ext (by simp [writePre, (mem_V.mp hq).1])⟩
        · exact ⟨.inr (.inr (⟨t, (mem_V.mp ht).2⟩, ⟨s, (mem_V.mp hs).2⟩)),
            Subtype.ext (by simp [writePre, (mem_V.mp ht).1])⟩⟩

private abbrev R := ℚ⟦X⟧
private noncomputable abbrev x : R := X
private noncomputable abbrev y : R := 1 + x
open scoped PowerSeries.WithPiTopology
private abbrev ratU : UniformSpace ℚ := ⊥
private abbrev ratT : TopologicalSpace ℚ := (⊥ : UniformSpace ℚ).toTopologicalSpace
attribute [local instance] ratU ratT

private abbrev FiniteGrades {α : Type*} (g : α → ℕ) := ∀ n, Finite {a // g a = n}
private lemma boundedGrade {α : Type*} {g : α → ℕ} (hg : FiniteGrades g) (n : ℕ) :
    Finite {a // g a ≤ n} := by
  let (i : Fin (n + 1)) : Finite {a // g a = i.val} := hg i.val
  exact Finite.of_injective (fun a => (⟨⟨g a.val, by have := a.prop; omega⟩, ⟨a.val, rfl⟩⟩ :
      Σ i : Fin (n + 1), {a // g a = i.val}))
    (fun a b h => Subtype.ext (congrArg (fun t => t.2.val) h))

-- For a fixed coefficient only objects of bounded length contribute.
private lemma weighted_summable {α : Type*} (g : α → ℕ) (hg : FiniteGrades g) (f : α → R) :
    Summable (fun a => x ^ (g a) * f a) := by
  classical
  apply (PowerSeries.WithPiTopology.summable_iff_summable_coeff _).mpr; intro n
  apply summable_of_hasFiniteSupport
  have h : {a | g a ≤ n}.Finite := Set.finite_coe_iff.mp (boundedGrade hg n)
  apply h.subset; intro a ha; by_contra bad
  apply ha
  change coeff n (X ^ (g a) * f a) = 0
  rw [coeff_X_pow_mul', ite_eq_right (show ¬ g a ≤ n from bad)]

private lemma count_series {α : Type*} (g : α → ℕ) (hg : FiniteGrades g) :
    HasSum (fun a => x ^ (g a)) (mk (fun n => (Nat.card {a // g a = n} : ℚ)) : R) := by
  classical
  apply (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff _).mpr; intro n
  let U := {a | g a = n}; let : Fintype U := Fintype.ofFinite U
  have base : HasSum (fun _ : U => (1:ℚ)) (Nat.card U : ℚ) := by
    rw [Nat.card_eq_fintype_card]; simpa using hasSum_fintype (fun _ : U => (1:ℚ))
  rw [coeff_mk]
  apply ((hasSum_subtype_iff_indicator (s := U) (f := fun _ => (1:ℚ))).mp base).congr_fun
  intro a; simp [x, coeff_X_pow, Set.indicator_apply, U, eq_comm]

private def plen (r : Prefix) := r.val.length
private def wlen {asc} (w : All asc) := w.val.length
private def pFiber (n) : {r : Prefix // plen r = n} ≃ ↥(V n) where
  toFun r := ⟨r.val.val, mem_V.mpr ⟨r.prop, r.val.prop⟩⟩
  invFun r := ⟨⟨r.val, (mem_V.mp r.prop).2⟩, (mem_V.mp r.prop).1⟩
  left_inv _ := rfl
  right_inv _ := rfl
private lemma pFinite : FiniteGrades plen := fun n => Finite.of_equiv _ (pFiber n).symm
private lemma pSum : HasSum (fun r : Prefix => x ^ (plen r)) P := by
  have eqn (n) := Nat.card_congr (pFiber n)
  simpa only [eqn, Nat.card_eq_finsetCard, P] using count_series plen pFinite

private def wFiber (asc n) : {w : All asc // wlen w = n} ≃ Words (Rel asc) n where
  toFun w := ⟨w.val.val, w.val.prop.1, w.val.prop.2, w.prop⟩
  invFun w := ⟨⟨w.val, w.prop.1, w.prop.2.1⟩, w.prop.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
private lemma wFinite (asc) : FiniteGrades (@wlen asc) := by
  intro n; apply Finite.of_injective (fun (w : {w : All asc // wlen w = n}) (i : Fin n) =>
    (⟨w.val.val[i.val]'(by have := w.prop; change w.val.val.length = n at this; omega), by
      have hi : i.val < w.val.val.length := by
        have := w.prop; change w.val.val.length = n at this; omega
      have := w.val.prop.2 i.val hi; omega⟩ : Fin (n + 1)))
  intro a b eqn; apply Subtype.ext; apply Subtype.ext
  apply List.ext_getElem (a.prop.trans b.prop.symm); intro i hi hj
  have hi : i < n := by
    have := a.prop; change a.val.val.length = n at this; omega
  exact congrArg Fin.val (congrFun eqn ⟨i, hi⟩)

private noncomputable abbrev F (asc) := invSeqAvoidGF (pats asc)
private lemma allSum (asc) : HasSum (fun w : All asc => x ^ (wlen w)) (1 + F asc) := by
  have card (n) : Nat.card {w : All asc // wlen w = n}=invSeqAvoidCount (pats asc) n :=
    Nat.card_congr ((wFiber asc n).trans (listEquiv (rel_iff asc) n).symm)
  have series := count_series (@wlen asc) (wFinite asc)
  convert series using 1; ext n; rw [coeff_mk, card, map_add, coeff_one]; cases n with
  | zero =>
    rw [(coeff_invSeqAvoidGF _ 0).1]; simp only [ite_true, add_zero]; norm_cast
    let : Unique {w : All asc // wlen w = 0} :=
      {default := ⟨⟨[], by simp [Ad, Bounded]⟩, rfl⟩,
          uniq := fun w => Subtype.ext (Subtype.ext (List.length_eq_zero_iff.mp w.prop))}
    rw [← card]; simp
  | succ n => rw [(coeff_invSeqAvoidGF _ n).2]; simp

-- The slack is the number of available tail letters if the next entry is tight.
-- Each letter may be omitted or included once, hence the weight (1 + x)^slack.
private def slack (r : Prefix) := plen r - lower r.val
private noncomputable abbrev wt (r : Prefix) : R := x ^ (plen r) * y ^ (slack r)
private noncomputable def H : R := ∑' r, wt r
private lemma hSum : HasSum wt H := (weighted_summable plen pFinite (fun r => y ^ (slack r))).hasSum

private lemma product_summable {α β : Type*} (g : α → ℕ) (k : β → ℕ) (hg : FiniteGrades g)
    (hk : FiniteGrades k)
    (f : β → R) : Summable (fun p : α × β => x ^ (g p.1) * (x ^ (k p.2) * f p.2)) := by
  have bounds : FiniteGrades (fun p : α × β => g p.1 + k p.2) := by
    intro n; let := boundedGrade hg n; let := boundedGrade hk n
    exact Finite.of_injective (fun p => (⟨p.val.1, by have := p.prop; omega⟩,
        ⟨p.val.2, by have := p.prop; omega⟩) :
      {p : α × β // g p.1 + k p.2 = n} → {a // g a ≤ n} × {b // k b ≤ n})
          (fun a b h => Subtype.ext (Prod.ext (congrArg (fun t => t.1.val) h)
            (congrArg (fun t => t.2.val) h)))
  simpa only [pow_add, mul_assoc] using weighted_summable _ bounds (fun p => f p.2)

private lemma prefix_weight_sum : H = 1 + x * P + x ^ 2 * y * (P * H) := by
  let f (n : PreNode) := wt (writePre n)
  have left : HasSum (f ∘ Sum.inl) (1:R) := by
    simp [f, writePre, wt, plen, slack, lower, Function.comp_def]
  have tight : HasSum (fun r : Prefix => f (.inr (.inl r))) (x * P) := by
    apply (pSum.mul_left x).congr_fun; intro r
    simp [f, writePre, wt, plen, slack, lower, pow_succ, mul_comm]
  have pair : HasSum (fun t : Prefix × Prefix => f (.inr (.inr t))) (x ^ 2 * y * (P * H)) := by
    have sm := product_summable plen plen pFinite pFinite (fun r => y ^ (slack r))
    apply ((pSum.mul hSum sm).mul_left (x ^ 2 * y)).congr_fun
    rintro ⟨p, s⟩
    have len := length_glue p.val.length s.val p.val
    have shift : slack (writePre (.inr (.inr (p, s)))) = slack s + 1 := by
      cases s with
      | mk s hs =>
        cases s with
        | nil => simp [writePre, slack, plen, lower, glue]
        | cons a s =>
          have bound := hs.2.2; simp [slack, writePre, lower, plen, glue] at *; omega
    change x ^ (glue p.val.length s.val p.val).length *
        y ^ (slack (writePre (.inr (.inr (p, s))))) = _
    rw [len, shift]; simp only [wt, plen, pow_add, pow_one]; ring
  have hh : HasSum f H := preEquiv.hasSum_iff.mpr hSum
  rw [add_assoc]
  exact hh.unique (HasSum.sum (f := f) left (HasSum.sum (f := f ∘ Sum.inr) tight pair))

private instance (I : Finset ℕ) : Fintype {s : Finset ℕ // s ⊆ I} :=
  Fintype.ofEquiv ↥I.powerset (Equiv.subtypeEquivRight fun _ => mem_powerset)

private lemma choice_sum (r : Prefix) :
    (∑ s : {s : Finset ℕ // s ⊆ Ico (lower r.val) (plen r)}, x ^ s.val.card) = y ^ (slack r) := by
  let I := Ico (lower r.val) (plen r)
  let e : {s : Finset ℕ // s ⊆ I} ≃ ↥I.powerset :=
    ⟨fun s => ⟨s.val, mem_powerset.mpr s.prop⟩, fun s => ⟨s.val, mem_powerset.mp s.prop⟩,
      fun _ => rfl, fun _ => rfl⟩
  calc _ = ∑ s : ↥I.powerset, x ^ s.val.card := Fintype.sum_equiv e
         (fun s => x ^ s.val.card) (fun s => x ^ s.val.card) (fun _ => rfl)
       _ = ∑ s ∈ I.powerset, x ^ s.card := by
         rw [univ_eq_attach]
         exact sum_attach I.powerset (fun s => x ^ s.card)
       _ = _ := by simpa [y, slack, I, add_comm] using sum_pow_mul_eq_add_pow x (1:R) I

private lemma words_eq (asc : Bool) : 1 + F asc = 1 + x * H + x ^ 2 * (P * (1 + F asc)) := by
  let f (n : Node asc) := x ^ (wlen (writeNode asc n))
  have total : HasSum f (1 + F asc) := (nodeEquiv asc).hasSum_iff.mpr (allSum asc)
  have nil : HasSum (f ∘ Sum.inl) (1:R) := by
    simp [f, writeNode, wlen, Function.comp_def]
  have ts : HasSum (fun t : Terminal => f (.inr (.inl t))) (x * H) := by
    have incl : Function.Injective (fun t : Terminal => (Sum.inr (Sum.inl t) : Node asc)) :=
      Sum.inr_injective.comp Sum.inl_injective
    refine (hSum.mul_left x).sigma_of_hasSum (fun r => ?_) (total.summable.comp_injective incl)
    have count : (∑ s : {s : Finset ℕ // s ⊆ Ico (lower r.val) (plen r)},
        f (.inr (.inl ⟨r, s⟩))) = x * wt r := by
      simp only [f, writeNode, wlen, endWord, List.length_append, List.length_reverse,
        List.length_cons, tail_length]
      change (∑ s : {s : Finset ℕ // s ⊆ Ico (lower r.val) (plen r)},
          x ^ (plen r + (s.val.card + 1))) = x * wt r
      simp only [pow_add, pow_one, ← mul_sum, ← sum_mul, choice_sum, wt]; ring
    rw [← count]; exact hasSum_fintype _
  have prod : HasSum (fun t : Prefix × All asc => f (.inr (.inr t)))
      (x ^ 2 * (P * (1 + F asc))) := by
    have sm := product_summable plen wlen pFinite (wFinite asc) (fun _ => (1:R))
    apply ((pSum.mul (allSum asc) (by simpa only [mul_one] using sm)).mul_left (x ^ 2)).congr_fun
    rintro ⟨r, s⟩
    simp only [f, wlen, writeNode, join, List.length_append, List.length_reverse,
      List.length_cons, List.length_map, plen, pow_add, pow_succ]; ring
  rw [add_assoc]
  exact total.unique (HasSum.sum (f := f) nil (HasSum.sum (f := f ∘ Sum.inr) ts prod))

private lemma normalized_sqrt (s : R) (hs : constantCoeff s = 1)
    (sq : s ^ 2 = 1 - 2 * x - 3 * x ^ 2) :
    s = 1 - x - 2 * x ^ 2 * P := by
  let t := 1 - x - 2 * x ^ 2 * P
  have t2 : t ^ 2 = 1 - 2 * x - 3 * x ^ 2 := by dsimp [t]; linear_combination (-4 * x ^ 2) * P_eq
  have ne : s + t ≠ 0 := by intro eqn; have := congrArg constantCoeff eqn; simp [t, x, hs] at this
  have eqn : (s - t) * (s + t) = 0 := by linear_combination sq - t2
  exact sub_eq_zero.mp ((mul_eq_zero.mp eqn).resolve_right ne)

private lemma common_series : F false = F true := by
  have eqn : (1 - x ^ 2 * P) * (F false - F true) = 0 := by
    linear_combination words_eq false - words_eq true
  have nz : (1:R) - x ^ 2 * P ≠ 0 := by intro e; have := congrArg constantCoeff e; simp [x] at this
  exact sub_eq_zero.mp ((mul_eq_zero.mp eqn).resolve_left nz)

-- Eliminate the marked prefix series, reduce the resulting quadratic in x²P
-- using the Motzkin equation, and rationalize with the conjugate factor.
private lemma closed_form (s : R) (hs : constantCoeff s = 1)
    (sq : s ^ 2 = 1 - 2 * x - 3 * x ^ 2) :
    2 * x ^ 3 * (1 + x) * (x ^ 2 + 2 * x + 2) * F false =
        1 - x ^ 2 - 4 * x ^ 3 - 7 * x ^ 4 - 5 * x ^ 5 - 2 * x ^ 6 -
          (1 + x + 2 * x ^ 2 + 2 * x ^ 3 + x ^ 4) * s := by
  rw [normalized_sqrt s hs sq]
  let q := x ^ 2 * P
  let a := 1 - y * x ^ 2
  let b := 1 + x + x ^ 2
  let N := x ^ 3 * y * (x ^ 2 + 2 * x + 2)
  have rel : q ^ 2 = (1 - x) * q - x ^ 2 := by dsimp only [q]; linear_combination - (x ^ 2) * P_eq
  have elim : (1 - q) * (1 - y * q) * (1 + F false) = y - x * q := by
    dsimp only [q, y]
    linear_combination (1 - (1 + x) * x ^ 2 * P) * words_eq false + x * prefix_weight_sum
  have simpK : (1 - q) * (1 - y * q) = a - b * q := by
    dsimp only [a, b, y]; linear_combination (1 + x) * rel
  rw [simpK] at elim
  have norm : N = (a - b * q) * (-x ^ 2 + b * q) := by
    dsimp only [N, a, b, y]; linear_combination (1 + x + x ^ 2) ^ 2 * rel
  rw [show 2 * x ^ 3 * (1 + x) * (x ^ 2 + 2 * x + 2) = 2 * N by dsimp only [N, y]; ring,
      show 2 * x ^ 2 * P = 2 * q by dsimp only [q]; ring]
  calc 2 * N * F false = 2 * (-x ^ 2 + b * q) * (y - x * q) - 2 * N := by
         linear_combination 2 * (-x ^ 2 + b * q) * elim + 2 * (1 + F false) * norm
       _ = _ := by dsimp only [N, b, y]; linear_combination (-2 * x * (1 + x + x ^ 2)) * rel

end EightPatternPair
open EightPatternPair PowerSeries in
/-- **Eight-pattern sets differing in 201 and 210: equivalence and generating function.** Write a
length-3 pattern as the word of its values, so $101$ is the pattern $(1, 0, 1)$. For a set $B$ of
patterns let $|I_n(B)|$ be the number of inversion sequences of length $n$ that avoid every
pattern in $B$, and let $F_B(x) = \sum_{n \ge 1} |I_n(B)| x^n \in \mathbb{Q}[[x]]$. Let
$B_\tau = \{000, 010, 100, 101, 102, 110, 120, \tau\}$. Then $|I_n(B_{201})| = |I_n(B_{210})|$
for every $n \ge 0$, and for every power series $s \in \mathbb{Q}[[x]]$ with constant term $1$
and $s^2 = 1 - 2x - 3x^2$,
$$
2x^3 (1 + x)(x^2 + 2x + 2) F_{B_{201}}(x) =
1 - x^2 - 4x^3 - 7x^4 - 5x^5 - 2x^6 - (1 + x + 2x^2 + 2x^3 + x^4) s.
$$

This is the paper's closed form for $F_{B_{201}}$ with the denominator cleared, where $s$ plays
the role of $\sqrt{1 - 2x - 3x^2}$.

Source: Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24
(2024), Article A76, Theorem 17 (`integers-2024-A76-thm-17`). -/
public theorem invSeq_wilf_eight_201_210_and_gf :
    invSeqAvoidCount ({![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 0, 2], ![1, 1, 0],
        ![1, 2, 0], ![2, 0, 1]} : Set (Fin 3 → ℕ)) =
      invSeqAvoidCount ({![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 0, 2], ![1, 1, 0],
        ![1, 2, 0], ![2, 1, 0]} : Set (Fin 3 → ℕ)) ∧
    ∀ s : ℚ⟦X⟧, constantCoeff s = 1 → s ^ 2 = 1 - 2 * X - 3 * X ^ 2 →
      2 * X ^ 3 * (1 + X) * (X ^ 2 + 2 * X + 2) *
          invSeqAvoidGF ({![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 0, 2], ![1, 1, 0],
            ![1, 2, 0], ![2, 0, 1]} : Set (Fin 3 → ℕ)) =
        1 - X ^ 2 - 4 * X ^ 3 - 7 * X ^ 4 - 5 * X ^ 5 - 2 * X ^ 6 -
          (1 + X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4) * s := by
  constructor
  · change invSeqAvoidCount (pats false) = invSeqAvoidCount (pats true)
    funext n;cases n with
    | zero =>
      unfold invSeqAvoidCount; congr 2; ext e
      simp [not_invSeqContainsPattern_of_lt (by decide : 0 < 3)]
    | succ n =>
      have eq := congrArg (coeff (n+1)) common_series
      simp only [F,(coeff_invSeqAvoidGF _ n).2] at eq;exact_mod_cast eq
  · exact closed_form

end MetaMathlibExt
