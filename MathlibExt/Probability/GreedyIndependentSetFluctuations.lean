/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RandomGraphIsolatedVertices
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Greedy independent sets in binomial random graphs

Scan a binomial graph on $n$ ordered labels, accepting a vertex if it has no earlier
accepted neighbor. The resulting set is maximal, not necessarily maximum. With
$q=1-p$ the mass of a prescribed set $S$ is
$q^{\binom{|S|}{2}}\prod_{i\notin S}(1-q^{|S\cap[0,i)|})$. Revealing the entire graph
on the first $t$ labels does not reveal the new row of potential edges. The acceptance
probability is therefore $q^{K_t}$, where $K_t$ denotes the number already accepted.

For $p<1$ let $a=q^{-1}-1$ and $Y_t=q^{-K_t}$. An acceptance adds $aY_t$ with probability
$1/Y_t$, so $Y_t$ has constant conditional drift $a$. Its mean is $1+at$ and its variance
is $a^3t(t-1)/2$. A fourth-moment bound for the centered counter controls the error when
undoing the transform. For $np_n\to c>0$, put $d_n=-\log q_n$ and $u_n=1+na_n$. We obtain

* $K_n/n\to \log(1+c)/c$ in mean square;
* $\operatorname{Var}(K_n)/n\to c/[2(1+c)^2]$;
* $\mathbb E K_n-\log(u_n)/d_n\to-c^2/[4(1+c)^2]$.

The last statement uses the **finite** center, not just its first-order equivalent.
No normal limit, optimal independent-set size or whole-coloring result is asserted.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*, Cambridge University Press,
2015, [DOI](https://doi.org/10.1017/CBO9781316339831),
[§1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=19) (not read; unverified) for the binomial
graph and [§7.4, Algorithm GREEDY and Theorem
7.9](https://www.math.cmu.edu/~af1p/Book.pdf#page=151), p. 141 (not read; unverified), for the first
color class and its known dense first-order behavior; the sections and page are not verified against
this edition. Here the least available label is chosen. The labeled probabilities and sparse
second-order formulas are derived here.
-/

noncomputable section
open Finset Function Filter Topology MeasureTheory ProbabilityTheory unitInterval
open MathlibExt.Probability.Combinatorics.RandomSubset
    MathlibExt.Combinatorics.RamseyErdosLowerBound
namespace MathlibExt.Probability.GreedyIndependentSetFluctuations

/-- **Greedy scan in label order.** At step $t$ accept vertex $t$ precisely when it
has no neighbor already present. Scanning past the end changes nothing.

Source: Frieze–Karoński, *Introduction to Random Graphs*, Cambridge University Press, 2015, [§7.4,
Algorithm GREEDY](https://www.math.cmu.edu/~af1p/Book.pdf#page=151) (not read; unverified), first
color class, choosing the least available label. -/
@[expose] public def scan {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ → Finset (Fin n)
  | 0 =>
    ∅
  | t + 1 =>
    let s := scan G t
    if h : t < n then
      let v : Fin n := ⟨t, h⟩
      if ∀ u ∈ s, ¬ G.Adj u v then insert v s else s
    else s

private def before {n} (s : Finset (Fin n)) (t : ℕ) := s.filter (fun x ↦ x.val < t)

private lemma in_before {n} {s : Finset (Fin n)} {t x} : x ∈ before s t ↔ x ∈ s ∧ x.val < t :=
    mem_filter

private lemma scan_succ {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {t} (h : t < n) :
    scan G (t + 1) = if ∀ u ∈ scan G t, ¬ G.Adj u ⟨t, h⟩ then
      insert ⟨t, h⟩ (scan G t) else scan G t := by
  rw [scan, dite_eq_left h]

private lemma small {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t) {x} (h : x ∈ scan G t) :
    x.val < t := by
  induction t with
  | zero =>
    simp [scan] at h
  | succ t ih =>
    by_cases l : t < n
    · rw [scan_succ G l] at h
      split_ifs at h with b
      · rcases mem_insert.mp h with rfl | a
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (ih a)
      · exact Nat.lt_succ_of_lt (ih h)
    · exact x.isLt.trans_le (by omega)

private lemma step_sub {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t) :
    scan G t ⊆ scan G (t + 1) := by
  by_cases l : t < n
  · rw [scan_succ G l]
    split_ifs
    · exact subset_insert ..
    · rfl
  · rw [scan, dite_eq_right l]

private lemma older {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {t} (h : t < n) :
    (scan G (t + 1)).erase ⟨t, h⟩ = scan G t := by
  have no : (⟨t, h⟩ : Fin n) ∉ scan G t := fun a ↦ lt_irrefl _ (small G t a)
  rw [scan_succ G h]
  split_ifs <;> simp [no]

private lemma independent {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t) :
    G.IsIndepSet ↑(scan G t) := by
  induction t with
  | zero =>
    simp [scan, SimpleGraph.isIndepSet_iff]
  | succ t ih =>
    by_cases l : t < n
    · rw [scan_succ G l]
      split_ifs with h
      · intro x hx y hy ne
        rcases mem_insert.mp hx with rfl | a <;> rcases mem_insert.mp hy with rfl | b
        · exact (ne rfl).elim
        · exact fun e ↦ h _ b e.symm
        · exact h _ a
        · exact ih a b ne
      · exact ih
    · simpa [scan, l] using ih

private lemma dominated {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t) {x : Fin n}
    (l : x.val < t) : x ∈ scan G t ∨ ∃ y ∈ scan G t, y.val < x.val ∧ G.Adj y x := by
  induction t with
  | zero =>
    omega
  | succ t ih =>
    by_cases same : x.val = t
    · subst t
      rw [scan_succ G x.isLt]
      split_ifs with h
      · exact Or.inl (mem_insert_self ..)
      · push Not at h
        obtain ⟨y, hy, e⟩ := h
        exact Or.inr ⟨y, hy, small G _ hy, e⟩
    · rcases ih (by omega) with a|⟨y, hy, lt, e⟩
      · exact Or.inl (step_sub G _ a)
      · exact Or.inr ⟨y, step_sub G _ hy, lt, e⟩

/-- **The output is maximal.** Every rejected vertex has an earlier accepted neighbor.
Maximality refers to inclusion; the greedy set need not have maximum cardinality.

Source: first independent class in Frieze–Karoński, *Introduction to Random Graphs*, Cambridge
University Press, 2015, [§7.4, proof of Theorem
7.9](https://www.math.cmu.edu/~af1p/Book.pdf#page=152) (not read; unverified). -/
public theorem maximal {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Maximal G.IsIndepSet ↑(scan G n) := by
  rw [SimpleGraph.isMaximalIndepSet_iff]
  refine ⟨independent .., ?_⟩
  intro T ind sub x hx
  rcases dominated G n x.isLt with yes|⟨y, hy, lt, e⟩
  · exact yes
  · exact (ind (sub hy) hx (Fin.ne_of_val_ne lt.ne) e).elim

private abbrev W (n : ℕ) := Pair n → Bool

private abbrev graphDec {n} (w : W n) : DecidableRel (pairGraph w).Adj := fun a b ↦ if h :
    a = b then isFalse (h ▸ (pairGraph w).loopless.irrefl a) else if e :
    w ⟨{a, b}, card_pair h⟩ = true then isTrue ⟨h, e⟩ else isFalse (fun ⟨_, v⟩ ↦ e v)

/-- **Accepted vertices in the binomial graph.** The randomness comes from the
independent undirected edge indicators; the order of the labels stays fixed.

Source: Frieze–Karoński, *Introduction to Random Graphs*, Cambridge University Press, 2015,
[§1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=19) (not read; unverified) for the model. -/
public def accepted {n} (w : Pair n → Bool) (t : ℕ) := @scan n (pairGraph w) (graphDec w) t

private def ok {n} (w : W n) (S : Finset (Fin n)) (v : Fin n) := ∀ u ∈ S, ¬(pairGraph w).Adj u v

private instance okDecidable {n} (w : W n) (S : Finset (Fin n)) (v : Fin n) :
    Decidable (ok w S v) := by
  letI := graphDec w
  unfold ok
  infer_instance

private lemma old_lt {n} (w : W n) (t) {x} (h : x ∈ accepted w t) : x.val < t :=
    @small n _ (graphDec w) t _ h

private lemma next {n t} (l : t < n) (w : W n) :
    accepted w (t + 1) = if ok w (accepted w t) ⟨t, l⟩ then insert ⟨t,
    l⟩ (accepted w t) else accepted w t := @scan_succ n _ (graphDec w) t l

private def past (n t : ℕ) := pairsIn (before (univ : Finset (Fin n)) t)

private lemma agree {n} (w b : W n) (t) (h : ∀ e ∈ past n t, w e = b e) :
    accepted w t = accepted b t := by
  induction t with
  | zero =>
    rfl
  | succ t ih =>
    by_cases l : t < n
    · have pre : past n t ⊆ past n (t + 1) := by
        intro e he
        apply mem_filter.mpr
        refine ⟨mem_univ _, ?_⟩
        intro x hx
        exact mem_filter.mpr ⟨mem_univ _, Nat.lt_succ_of_lt (in_before.mp
            ((mem_filter.mp he).2 hx)).2⟩
      have eq := ih (fun e he ↦ h e (pre he))
      rw [next l, next l, eq]
      have same (x) (hx : x ∈ accepted b t) :
          (pairGraph w).Adj x ⟨t, l⟩ ↔ (pairGraph b).Adj x ⟨t, l⟩ := by
        have xl := old_lt b t hx
        have ne : x ≠ ⟨t, l⟩ := Fin.ne_of_val_ne xl.ne
        let e : Pair n := ⟨{x, ⟨t, l⟩}, card_pair ne⟩
        have el : e ∈ past n (t + 1) := mem_filter.mpr ⟨mem_univ _, insert_subset (in_before.mpr
            ⟨mem_univ _, Nat.lt_succ_of_lt xl⟩) (singleton_subset_iff.mpr (in_before.mpr
            ⟨mem_univ _, Nat.lt_succ_self _⟩))⟩
        have ew := h e el
        constructor <;> rintro ⟨_, v⟩
        · exact ⟨ne, ew ▸ v⟩
        · exact ⟨ne, ew.symm ▸ v⟩
      have iff : ok w (accepted b t) ⟨t, l⟩ ↔ ok b (accepted b t) ⟨t, l⟩ :=
          ⟨fun g x h ↦ mt (same x h).mpr (g x h), fun g x h ↦ mt (same x h).mp (g x h)⟩
      simp only [iff]
    · have pre : past n t ⊆ past n (t + 1) := by
        intro e he
        exact mem_filter.mpr ⟨mem_univ _, fun x hx ↦ in_before.mpr ⟨mem_univ _,
            Nat.lt_succ_of_lt (in_before.mp ((mem_filter.mp he).2 hx)).2⟩⟩
      have eq := ih (fun e he ↦ h e (pre he))
      simpa only [accepted, scan, dite_eq_right l] using eq

private def μ (n : ℕ) (p : I) := randomSubsetLaw (fun _ : Pair n ↦ p)

private instance isProbabilityMeasure_μ {n} (p : I) : IsProbabilityMeasure (μ n p) := by
  unfold μ
  infer_instance
-- Restrict to disjoint blocks of coordinates before invoking product independence.

private lemma factor {n} (p : I) (A D : Finset (Pair n)) (dis : Disjoint A D) (E : Set (W n))
    (loc : ∀ u ∈ E, ∀ v, (∀ e ∈ A, u e = v e) → v ∈ E) :
    (μ n p).real (E ∩ avoidEvent D) = (μ n p).real E * (1 - (p : ℝ)) ^ D.card := by
  classical
  let take (s : Finset (Pair n)) (w : W n) (e : s) := w e.val
  have coords : iIndepFun (fun (i : Pair n) (w : W n) ↦ w i) (μ n p) :=
      iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have ind := iIndepFun.indepFun_finset A D dis coords (fun i ↦ measurable_pi_apply i)
  let EA := take A '' E
  let none : Set (D → Bool) := {v | ∀ e, v e = false}
  have ra : take A ⁻¹' EA = E := by
    ext w
    constructor
    · rintro ⟨u, hu, h⟩
      apply loc u hu w
      intro e he
      exact congrFun h ⟨e, he⟩
    · intro h
      exact ⟨w, h, rfl⟩
  have rd : take D ⁻¹' none = avoidEvent D := by
    ext w
    constructor
    · intro h e he
      exact h ⟨e, he⟩
    · intro h e
      exact h _ e.2
  have z := ind.measure_inter_preimage_eq_mul EA none (Set.toFinite EA).measurableSet
      (Set.toFinite none).measurableSet
  change μ n p (take A ⁻¹' EA ∩ take D ⁻¹' none) = _ at z
  rw [ra, rd] at z
  change μ n p (E ∩ avoidEvent D) = μ n p E * μ n p (avoidEvent D) at z
  rw [measureReal_def, z, ENNReal.toReal_mul]
  change _ = (μ n p).real E * _
  have row : (μ n p (avoidEvent D)).toReal = (1 - (p : ℝ)) ^ D.card := by
    simpa [μ, measureReal_def] using randomSubsetLaw_real_avoidEvent (fun _ : Pair n ↦ p) D
  rw [row]
  rfl
open MathlibExt.Combinatorics.SimpleGraph.RandomGraphIsolatedVertices

private def rows {n} (S : Finset (Fin n)) (v : Fin n) :=
    (pairsAt v).filter (fun e ↦ ∃ x ∈ S, x ∈ e.val ∧ x ≠ v)

private lemma row_avoid {n} {S : Finset (Fin n)} {v : Fin n} (w : W n) :
    ok w S v ↔ w ∈ avoidEvent (rows S v) := by
  constructor
  · intro good e he
    obtain ⟨atv, x, hx, xe, ne⟩ := mem_filter.mp he
    have ve := (mem_filter.mp atv).2
    have eq : e.val = {x, v} := by
      apply eq_of_subset_of_card_le (insert_subset xe (singleton_subset_iff.mpr ve)) _ |>.symm
      rw [e.2, card_pair ne]
    have zero : w ⟨{x, v}, card_pair ne⟩ = false := by
      cases h : w ⟨{x, v}, card_pair ne⟩
      · rfl
      · exact (good x hx ⟨ne, h⟩).elim
    have e' : e = ⟨{x, v}, card_pair ne⟩ := Subtype.ext eq
    simpa only [e'] using zero
  · intro avoid x hx ⟨ne, h⟩
    have p : (⟨{x, v}, card_pair ne⟩ : Pair n) ∈ rows S v :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp⟩, x, hx, by simp, ne⟩
    have b := avoid _ p
    rw [h] at b
    contradiction

private lemma row_card {n} {S : Finset (Fin n)} {v : Fin n} (out : v ∉ S) :
    (rows S v).card = S.card := by
  symm
  apply card_bij (fun x hx ↦ (⟨{x, v}, card_pair (fun e ↦ out (e ▸ hx))⟩ : Pair n))
  · intro x hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp⟩, x, hx, by simp, fun e ↦
        out (e ▸ hx)⟩
  · intro x hx y hy eq
    have e : ({x, v} : Finset (Fin n)) = {y, v} := congrArg Subtype.val eq
    have h : x ∈ ({y, v} : Finset (Fin n)) := by
      rw [← e]
      simp
    exact (mem_insert.mp h).resolve_right (fun p ↦ out ((mem_singleton.mp p) ▸ hx))
  · intro e he
    obtain ⟨atv, x, hx, xe, ne⟩ := mem_filter.mp he
    refine ⟨x, hx, Subtype.ext ?_⟩
    apply eq_of_subset_of_card_le (insert_subset xe (singleton_subset_iff.mpr
        (mem_filter.mp atv).2))
    rw [e.2, card_pair ne]

private lemma past_rows {n t} (l : t < n) (S : Finset (Fin n)) :
    Disjoint (past n t) (rows S ⟨t, l⟩) := by
  apply Finset.disjoint_left.mpr
  intro e he h
  have v := (mem_filter.mp (mem_filter.mp h).1).2
  exact lt_irrefl _ (in_before.mp ((mem_filter.mp he).2 v)).2

private def event {n} (p : I) (E : W n → Prop) := (μ n p).real {w | E w}

private lemma one_step {n t} (p : I) (l : t < n) (S : Finset (Fin n)) (out : (⟨t, l⟩ : Fin n) ∉ S)
    (E : Set (W n)) (loc : ∀ u ∈ E, ∀ v, (∀ e ∈ past n t, u e = v e) → v ∈ E) :
    (μ n p).real (E ∩ {w | ok w S ⟨t, l⟩}) = (μ n p).real E * (1 - (p : ℝ)) ^ S.card := by
  have eq : {w : W n | ok w S ⟨t, l⟩} = avoidEvent (rows S ⟨t, l⟩) :=
      Set.ext (row_avoid (S := S) (v := ⟨t, l⟩))
  rw [eq, factor p _ _ (past_rows l S) E loc, row_card out]

private def state {n} (p : I) (t : ℕ) (S : Finset (Fin n)) := event p (fun w ↦ accepted w t = S)

private lemma yes {n t} (p : I) (l : t < n) (S : Finset (Fin n)) (out : (⟨t, l⟩ : Fin n) ∉ S) :
    event p (fun w ↦ accepted w t = S ∧ ok w S ⟨t, l⟩) = state p t S * (1 - (p : ℝ)) ^ S.card :=
    one_step p l S out {w | accepted w t = S} (fun u hu v h ↦ (agree u v t h).symm.trans hu)

private lemma no {n t} (p : I) (l : t < n) (S : Finset (Fin n)) (out : (⟨t, l⟩ : Fin n) ∉ S) :
    event p (fun w ↦ accepted w t = S ∧ ¬ ok w S ⟨t, l⟩) = state p t S *
    (1 - (1 - (p : ℝ)) ^ S.card) := by
  let A := {w : W n | accepted w t = S}
  let D := {w : W n | accepted w t = S ∧ ok w S ⟨t, l⟩}
  have sub : D ⊆ A := fun _ h ↦ h.1
  have eq : {w : W n | accepted w t = S ∧ ¬ ok w S ⟨t, l⟩} = A \ D := by
    ext
    simp only [A, D, Set.mem_sdiff, Set.mem_ofPred_eq]
    tauto
  rw [event, eq, measureReal_sdiff (μ := μ n p) sub (Set.toFinite D).measurableSet]
  change state p t S - event p _ = _
  rw [yes p l S out]
  ring

private lemma state_step {n t} (p : I) (l : t < n) (S : Finset (Fin n)) :
    state p (t + 1) S = state p t (S.erase ⟨t, l⟩) * (if (⟨t,
    l⟩ : Fin n) ∈ S then (1 - (p : ℝ)) ^ (S.erase ⟨t, l⟩).card else 1 - (1 - (p :
    ℝ)) ^ (S.erase ⟨t, l⟩).card) := by
  let v : Fin n := ⟨t, l⟩
  let D := S.erase v
  have out : v ∉ D := notMem_erase v S
  have old (w : W n) : (accepted w (t + 1)).erase v = accepted w t := @older n _ (graphDec w) t l
  have act (w : W n) : v ∈ accepted w (t + 1) ↔ ok w (accepted w t) v := by
    rw [next l]
    by_cases k : ok w (accepted w t) v
    · rw [ite_eq_left k]
      exact iff_of_true (mem_insert_self ..) k
    · rw [ite_eq_right k]
      exact iff_of_false (fun h ↦ lt_irrefl _ (old_lt w t h)) k
  by_cases inv : v ∈ S
  · rw [ite_eq_left inv, ← yes p l D out]
    apply congrArg (event p)
    funext w
    apply propext
    constructor
    · intro h
      have eq : accepted w t = D := (old w).symm.trans (congrArg (fun s : Finset (Fin n) ↦
          s.erase v) h)
      exact ⟨eq, eq ▸ (act w).mp (h.symm ▸ inv)⟩
    · rintro ⟨eq, ok⟩
      rw [next l, eq, ite_eq_left ok, insert_erase inv]
  · rw [ite_eq_right inv, ← no p l D out]
    apply congrArg (event p)
    funext w
    apply propext
    constructor
    · intro h
      have eq : accepted w t = D := (old w).symm.trans (congrArg (fun s : Finset (Fin n) ↦
          s.erase v) h)
      exact ⟨eq, fun g ↦ inv (h ▸ (act w).mpr (eq.symm ▸ g))⟩
    · rintro ⟨eq, h⟩
      rw [next l, eq, ite_eq_right h]
      exact erase_eq_of_notMem inv

private lemma prefix_succ {n t} (l : t < n) (S : Finset (Fin n)) :
    before S (t + 1) = if (⟨t, l⟩ : Fin n) ∈ S then insert ⟨t, l⟩ (before S t) else before S t := by
  let v : Fin n := ⟨t, l⟩
  change before S (t + 1) = if v ∈ S then insert v (before S t) else before S t
  ext x
  by_cases eq : x = v
  · subst x
    by_cases h : v ∈ S <;> simp [h, in_before, v] at *
  · have ne : x.val ≠ t := fun e ↦ eq (Fin.ext e)
    have le : x.val < t + 1 ↔ x.val < t := by
      omega
    by_cases h : v ∈ S <;> simp only [h, ite_true, ite_false, mem_insert, eq, false_or, in_before,
        le]

private lemma prefix0 {n} (s : Finset (Fin n)) : before s 0 = ∅ := by
  simp [before]

private lemma prefixN {n} (s : Finset (Fin n)) : before s n = s :=
    filter_true_of_mem (fun x _ ↦ x.isLt)

private lemma atom {n} (p : I) (S : Finset (Fin n)) {t} (lt : t ≤ n) :
    state p t (before S t) = (1 - (p : ℝ)) ^ ((before S t).card.choose 2) * ∏ i ∈ before
    (univ \ S) t, (1 - (1 - (p : ℝ)) ^ (before S i.val).card) := by
  induction t with
  | zero =>
    simp [prefix0, state, event, accepted, scan]
  | succ t ih =>
    let v : Fin n := ⟨t, by omega⟩
    have l : t < n := by
      omega
    have out (T : Finset (Fin n)) : v ∉ before T t := fun h ↦ lt_irrefl _ (in_before.mp h).2
    have eq : (before S (t + 1)).erase v = before S t := by
      rw [prefix_succ l]
      by_cases h : v ∈ S
      · rw [ite_eq_left h, erase_insert (out _)]
      · rw [ite_eq_right h, erase_eq_of_notMem (out _)]
    rw [state_step p l, eq, ih (by omega)]
    have mem : v ∈ before S (t + 1) ↔ v ∈ S := by
      simp [before, v]
    by_cases s : v ∈ S
    · rw [ite_eq_left (mem.mpr s), prefix_succ l S, ite_eq_left s, card_insert_of_notMem (out S),
          prefix_succ l (univ \ S), ite_eq_right (show v ∉ univ \ S from fun h ↦
          (Finset.mem_sdiff.mp h).2 s), Nat.choose_succ_succ]
      simp only [Nat.choose_one_right, pow_add]
      ring
    · rw [ite_eq_right (fun h ↦ s (mem.mp h)), prefix_succ l S, ite_eq_right s,
          prefix_succ l (univ \ S), ite_eq_left (mem_sdiff.mpr ⟨mem_univ _, s⟩),
          prod_insert (out _)]
      dsimp [v]
      ring

private def E {n} (p : I) (F : W n → ℝ) := ∑ w, (μ n p).real {w} * F w

private lemma E_add {n} (p : I) (F G : W n → ℝ) : E p (fun w ↦ F w + G w) = E p F + E p G := by
  simp [E, mul_add, sum_add_distrib]

private lemma E_mul {n} (p : I) (a : ℝ) (F : W n → ℝ) : E p (fun w ↦ a * F w) = a * E p F := by
  unfold E
  rw [mul_sum]
  apply sum_congr rfl
  intro _ _
  ring

private lemma E_sub {n} (p : I) (F G : W n → ℝ) : E p (fun w ↦ F w - G w) = E p F - E p G := by
  simp [E, mul_sub, sum_sub_distrib]

private lemma E_mono {n} (p : I) {F G : W n → ℝ} (h : ∀ w, F w ≤ G w) : E p F ≤ E p G :=
    sum_le_sum (fun w _ ↦ mul_le_mul_of_nonneg_left (h w) measureReal_nonneg)

private lemma finite_pr {n} (p : I) (s : Finset (W n)) :
    (μ n p).real (s : Set (W n)) = ∑ w ∈ s, (μ n p).real {w} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert w s hw ih =>
    rw [coe_insert, ← Set.singleton_union, measureReal_union (by simpa using
      hw) s.finite_toSet.measurableSet, sum_insert hw, ih]

private lemma E_const {n} (p : I) (b : ℝ) : E (n := n) p (fun _ ↦ b) = b := by
  unfold E
  rw [← sum_mul, ← finite_pr, coe_univ]
  simp [measureReal_def]

private lemma mass {n} (p : I) (P : W n → Prop) [DecidablePred P] :
    (∑ w ∈ univ.filter P, (μ n p).real {w}) = event p P := by
  rw [← finite_pr]
  unfold event
  congr 1
  ext
  simp

private lemma E_bound {n} (p : I) (F : W n → ℝ) : |E p F| ≤ E p (fun w ↦ |F w|) := by
  unfold E
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro w _
  rw [abs_mul, abs_of_nonneg measureReal_nonneg]

private def K {n} (w : W n) (t) := (accepted w t).card
-- Group by the entire accepted set before averaging tests of the old and new counts.

private lemma kernel {n t} (p : I) (l : t < n) (F : ℕ → ℕ → ℝ) :
    E (n := n) p (fun w ↦ F (K w t) (K w (t + 1))) = E (n := n) p (fun w ↦ (1 - (p : ℝ)) ^ (K w t) *
    F (K w t) (K w t + 1) + (1 - (1 - (p : ℝ)) ^ (K w t)) * F (K w t) (K w t)) := by
  classical
  let q := 1 - (p : ℝ)
  let v : Fin n := ⟨t, l⟩
  let A (S : Finset (Fin n)) := (univ : Finset (W n)).filter (fun w ↦ accepted w t = S)
  let prob (w : W n) := (μ n p).real {w}
  let g (S : Finset (Fin n)) := q ^ S.card * F S.card (S.card + 1) + (1 - q ^ S.card) *
      F S.card S.card
  unfold E
  rw [← sum_fiberwise univ (fun w : W n ↦ accepted w t), ← sum_fiberwise univ (fun w : W n ↦
    accepted w t) (fun w ↦ (μ n p).real {w} * ((1 - (p : ℝ)) ^ (K w t) * F (K w t) (K w t + 1) +
    (1 - (1 - (p : ℝ)) ^ (K w t)) * F (K w t) (K w t)))]
  apply sum_congr rfl
  intro S _
  change (∑ w ∈ A S, prob w * F (K w t) (K w (t + 1))) = ∑ w ∈ A S, prob w * g (accepted w t)
  have eq (w) (hw : w ∈ A S) := (mem_filter.mp hw).2
  rw [sum_congr rfl (f := fun w ↦ prob w * g (accepted w t)) (g := fun w ↦ prob w * g S) (fun w hw ↦
    by rw [eq w hw]), ← sum_mul]
  by_cases out : v ∈ S
  · have em : A S = ∅ := eq_empty_iff_forall_notMem.mpr (fun w hw ↦
        lt_irrefl _ (old_lt w t ((eq w hw).symm ▸ out)))
    simp [em]
  · let P := fun w : W n ↦ ok w S v
    have split : (∑ w ∈ A S, prob w * F (K w t) (K w (t + 1))) = (∑ w ∈ (A S).filter P, prob w) *
        F S.card (S.card + 1) + (∑ w ∈ (A S).filter (fun w ↦ ¬ P w), prob w) * F S.card S.card := by
      rw [sum_mul, sum_mul, sum_filter (s := A S) (p := P), sum_filter (s := A S) (p := fun w ↦
        ¬ P w), ← sum_add_distrib]
      apply sum_congr rfl
      intro w hw
      have b := eq w hw
      unfold K
      rw [next l, b]
      by_cases h : P w
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (not_not.mpr h), card_insert_of_notMem out,
            add_zero]
      · rw [ite_eq_right h, ite_eq_right h, ite_eq_left h, zero_add]
    have up : (A S).filter P = univ.filter (fun w : W n ↦ accepted w t = S ∧ ok w S v) := by
      ext
      simp [A, P]
    have down : (A S).filter (fun w ↦ ¬ P w) = univ.filter (fun w : W n ↦ accepted w t = S ∧
        ¬ ok w S v) := by
      ext
      simp [A, P]
    rw [split, up, down]
    dsimp only [A, prob]
    rw [mass, mass, mass, yes p l S out, no p l S out]
    unfold state g q
    ring

private def q (p : I) : ℝ := 1 - p

private def a (p : I) := (q p)⁻¹ - 1

private def Y (p : I) (k : ℕ) := (q p)⁻¹ ^ k

private def u (p : I) (t : ℕ) := 1 + a p * t

private def D (p : I) (t k : ℕ) := Y p k - u p t

private def d (p : I) := -Real.log (q p)

private lemma ap {p : I} (h : (p : ℝ) < 1) : 0 ≤ a p := by
  have pos : 0 < q p := sub_pos.mpr h
  have le : q p ≤ 1 := by
    dsimp [q]
    linarith [p.2.1]
  unfold a
  exact sub_nonneg.mpr ((one_le_inv₀ pos).mpr le)

private lemma Y_ge {p : I} (h : (p : ℝ) < 1) (k) : 1 ≤ Y p k := by
  have z := ap h
  unfold Y
  apply one_le_pow₀
  unfold a at z
  linarith

private lemma up_ge {p : I} (h : (p : ℝ) < 1) (t) : 1 ≤ u p t := by
  unfold u
  have z := ap h
  linarith [mul_nonneg z (Nat.cast_nonneg (α := ℝ) t)]

private lemma prob_id {p : I} (h : (p : ℝ) < 1) (k) : (q p) ^ k * Y p k = 1 := by
  unfold Y
  rw [← mul_pow, mul_inv_cancel₀ (show q p ≠ 0 from (sub_pos.mpr h).ne'), one_pow]

private lemma Y_succ (p : I) (k) : Y p (k + 1) = Y p k + a p * Y p k := by
  unfold Y a
  rw [pow_succ]
  ring

private lemma u_succ (p : I) (t) : u p (t + 1) = u p t + a p := by
  unfold u
  push_cast
  ring

private lemma mean_Y {n} (p : I) (h : (p : ℝ) < 1) {t} (lt : t ≤ n) :
    E (n := n) p (fun w ↦ Y p (K w t)) = u p t := by
  induction t with
  | zero =>
    simp only [K, accepted, scan, card_empty, Y, pow_zero, E_const, u, Nat.cast_zero, mul_zero,
      add_zero]
  | succ t ih =>
    have row (k) : q p ^ k * Y p (k + 1) + (1 - q p ^ k) * Y p k = Y p k + a p := by
      rw [Y_succ]
      linear_combination a p * prob_id h k
    rw [kernel p (show t < n by omega) (fun _ j ↦ Y p j)]
    change E (n := n) p (fun w ↦ q p ^ (K w t) * Y p (K w t + 1) + (1 - q p ^ (K w t)) *
        Y p (K w t)) = _
    simp_rw [row]
    rw [E_add, E_const, ih (by omega), u_succ]

private lemma centered2 {n} (p : I) (h : (p : ℝ) < 1) {t} (lt : t ≤ n) :
    E (n := n) p (fun w ↦ D p t (K w t) ^ 2) = a p ^ 3 * (t : ℝ) * (t - 1) / 2 := by
  induction t with
  | zero =>
    simp [K, accepted, scan, D, u, Y, E_const]
  | succ t ih =>
    have row (k) : q p ^ k * D p (t + 1) (k + 1) ^ 2 + (1 - q p ^ k) * D p (t + 1) k ^ 2 =
        D p t k ^ 2 + a p ^ 2 * (Y p k - 1) := by
      unfold D
      rw [Y_succ, u_succ]
      linear_combination (2 * a p * (Y p k - u p t) + a p ^ 2 * (Y p k - 2)) * prob_id h k
    rw [kernel p (show t < n by omega) (fun _ j ↦ D p (t + 1) j ^ 2)]
    change E (n := n) p (fun w ↦ q p ^ (K w t) * D p (t + 1) (K w t + 1) ^ 2 + (1 - q p ^ (K w t)) *
        D p (t + 1) (K w t) ^ 2) = _
    simp_rw [row]
    rw [E_add, E_mul, E_sub, E_const, mean_Y p h (by omega : t ≤ n), ih (by omega)]
    unfold u
    push_cast
    ring

private def bound (p : I) (n : ℕ) := a p * Real.exp (a p * n)

private lemma bounds_delta {n} (p : I) (h : (p : ℝ) < 1) {k} (le : k ≤ n) :
    |a p * (Y p k - 1)| ≤ bound p n ∧ |-a p| ≤ bound p n := by
  have A := ap h
  have Y1 := Y_ge h k
  have b : 1 ≤ Real.exp (a p * n) := Real.one_le_exp (by positivity)
  have z : Y p k ≤ Real.exp (a p * n) := by
    unfold Y
    have one : (q p)⁻¹ ≤ Real.exp (a p) := by
      simpa only [a, sub_add_cancel] using Real.add_one_le_exp (a p)
    apply (pow_le_pow_left₀ (by unfold q; positivity) one k).trans _
    rw [← Real.exp_nat_mul]
    apply Real.exp_monotone
    rw [mul_comm (k : ℝ)]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) A
  unfold bound
  rw [abs_neg, abs_of_nonneg A, abs_of_nonneg (mul_nonneg A (sub_nonneg.mpr Y1))]
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) A, le_mul_of_one_le_right A b⟩

private lemma step_pow4 (x z b : ℝ) (h : |z| ≤ b) :
    (x + z) ^ 4 ≤ x ^ 4 + 4 * x ^ 3 * z + 8 * x ^ 2 * b ^ 2 + 3 * b ^ 4 := by
  have hz : z ^ 2 ≤ b ^ 2 := (sq_abs z) ▸ (pow_le_pow_left₀ (abs_nonneg z) h 2)
  have h4 := mul_self_le_mul_self (sq_nonneg z) hz
  have v := mul_le_mul_of_nonneg_left hz (sq_nonneg x)
  nlinarith only [sq_nonneg (x * z - z ^ 2), v, h4]
-- A uniform bound on the centered increments controls the fourth moment. The cubic
-- drift term disappears after averaging over the next row.

private lemma centered4 {n} (p : I) (h : (p : ℝ) < 1) {t} (lt : t ≤ n) :
    E (n := n) p (fun w ↦ D p t (K w t) ^ 4) ≤ 4 * (t : ℝ) ^ 2 * (bound p n) ^ 4 := by
  let b := bound p n
  have A := ap h
  have Ymax : 1 ≤ Real.exp (a p * n) := Real.one_le_exp (by positivity)
  have variance {s} (l : s ≤ n) : E (n := n) p (fun w ↦ D p s (K w s) ^ 2) ≤ (s : ℝ) * b ^ 2 := by
    rw [centered2 p h l]
    have ubd : a p * (s : ℝ) ≤ Real.exp (a p * n) :=
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr l) A).trans (le_trans (by linarith)
        (Real.add_one_le_exp (a p * n)))
    have b0 : (s : ℝ) - 1 ≤ s := by
      linarith
    have ub : a p * ((s : ℝ) - 1) / 2 ≤ (Real.exp (a p * n)) ^ 2 := by
      have v := mul_le_mul_of_nonneg_left b0 A
      nlinarith [sq_nonneg (Real.exp (a p * n) - 1)]
    have z := mul_le_mul_of_nonneg_left ub (show 0 ≤ (s : ℝ) * (a p) ^ 2 by positivity)
    dsimp [b, bound]
    nlinarith only [z]
  induction t with
  | zero =>
    simp [D, Y, u, K, accepted, scan, E_const]
  | succ t ih =>
    have row (k) (kn : k ≤ n) : q p ^ k * D p (t + 1) (k + 1) ^ 4 + (1 - q p ^ k) * D p (t +
        1) k ^ 4 ≤ D p t k ^ 4 + 8 * b ^ 2 * D p t k ^ 2 + 3 * b ^ 4 := by
      have yes := step_pow4 (D p t k) _ _ (bounds_delta p h kn).1
      have no := step_pow4 (D p t k) _ _ (bounds_delta p h kn).2
      have q0 : 0 ≤ q p := sub_nonneg.mpr p.2.2
      have q1 : q p ≤ 1 := by
        unfold q
        linarith [p.2.1]
      have v := add_le_add (mul_le_mul_of_nonneg_left yes (pow_nonneg q0 k))
          (mul_le_mul_of_nonneg_left no (show 0 ≤ 1 - q p ^ k from
          sub_nonneg.mpr (pow_le_one₀ q0 q1)))
      have y : D p (t + 1) (k + 1) = D p t k + a p * (Y p k - 1) := by
        unfold D
        rw [Y_succ, u_succ]
        ring
      have stay : D p (t + 1) k = D p t k + -a p := by
        unfold D
        rw [u_succ]
        ring
      rw [y, stay]
      linear_combination v + 4 * (D p t k) ^ 3 * a p * prob_id h k
    rw [kernel p (show t < n by omega) (fun _ j ↦ D p (t + 1) j ^ 4)]
    apply le_trans (E_mono p (fun w : W n ↦ row (K w t) ((card_le_univ _).trans_eq
        (Fintype.card_fin n)))) _
    rw [E_add, E_add, E_mul, E_const]
    have z := mul_le_mul_of_nonneg_left (variance (show t ≤ n by omega)) (show 0 ≤ 8 *
        b ^ 2 by positivity)
    have prev := ih (by omega)
    change _ ≤ 4 * ((t + 1 : ℕ) : ℝ) ^ 2 * b ^ 4
    push_cast
    dsimp only [b] at *
    nlinarith only [z, prev, sq_nonneg ((bound p n) ^ 2)]

private lemma mvt {F G : ℝ → ℝ} {u y b : ℝ} (hu : 1 ≤ u) (hy : 1 ≤ y) (der : ∀ z, 1 ≤ z →
    HasDerivAt F (G z) z) (bd : ∀ z, 1 ≤ z → |z - u| ≤ |y - u| → |G z| ≤ b) : |F y - F u| ≤
    b*|y - u| := by
  let s := Set.uIcc u y
  have z1 (z) (hz : z ∈ s) : 1 ≤ z := (le_min hu hy).trans hz.1
  have diff (z) (hz : z ∈ s) : |z - u| ≤ |y - u| := by
    have lo := hz.1
    have hi := hz.2
    change min u y ≤ z at lo
    change z ≤ max u y at hi
    rcases le_total u y with h | h <;> simp [h] at lo hi <;> rw [abs_le] <;> constructor <;>
        linarith [le_abs_self (y - u), neg_le_abs (y - u)]
  exact (convex_Icc (min u y) (max u y)).norm_image_sub_le_of_norm_hasDerivWithin_le (fun z hz ↦
      (der z (z1 z hz)).hasDerivWithinAt) (fun z hz ↦
      bd z (z1 z hz) (diff z hz)) Set.left_mem_uIcc Set.right_mem_uIcc
-- Along the interval between the counter and its mean, the logarithm has argument
-- at least one. Bounding derivatives there gives global quadratic and cubic remainders.

private lemma log_expansion {u y : ℝ} (hu : 1 ≤ u) (hy : 1 ≤ y) :
    |Real.log y - Real.log u| ≤ |y - u| ∧ |Real.log y - Real.log u - (y - u) / u| ≤ (y - u) ^ 2 ∧
    |Real.log y - Real.log u - (y - u) / u + (y - u) ^ 2 / (2 * u ^ 2)| ≤ |y - u|^3 := by
  have up : 0 < u := by
    linarith
  have lin := mvt (F := Real.log) (G := fun z ↦ z⁻¹) hu hy (fun z hz ↦
      Real.hasDerivAt_log (by linarith)) (b :=
      1) (fun z hz _ ↦ by rw [abs_of_nonneg (by positivity)]; exact inv_le_one_of_one_le₀ hz)
  rw [one_mul] at lin
  refine ⟨lin, ?_, ?_⟩
  · let F (z : ℝ) := Real.log z - (z - u) / u
    have der (z : ℝ) (hz : 1 ≤ z) : HasDerivAt F (-(z - u) / (z * u)) z := by
      have h := (Real.hasDerivAt_log (show z ≠ 0 by linarith)).sub
          (((hasDerivAt_id z).sub_const u).div_const u)
      have zn : z ≠ 0 := by
        linarith
      convert h using 1 <;> first | rfl | (field_simp; ring)
    have l := mvt hu hy der (b := |y - u|) (fun z hz zz ↦ by
      rw [abs_div, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) up.le)]
      exact (div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hz hu)).trans zz)
    dsimp [F] at l
    rw [sub_self, zero_div, sub_zero, ← sq, sq_abs] at l
    convert l using 2
    ring
  · let F (z : ℝ) := Real.log z - (z - u) / u + (z - u) ^ 2 / (2 * u ^ 2)
    have der (z : ℝ) (hz : 1 ≤ z) : HasDerivAt F ((z - u) ^ 2 / (z * u ^ 2)) z := by
      have h := ((Real.hasDerivAt_log (show z ≠ 0 by linarith)).sub
          (((hasDerivAt_id z).sub_const u).div_const u)).add
          ((((hasDerivAt_id z).sub_const u).pow 2).div_const (2 * u ^ 2))
      have zn : z ≠ 0 := by
        linarith
      convert h using 1
      · rfl
      · simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
        field_simp; ring
    have l := mvt hu hy der (b := |y - u| ^ 2) (fun z hz zz ↦ by
      rw [abs_of_nonneg (by positivity)]
      apply (div_le_self (sq_nonneg _) (one_le_mul_of_one_le_of_one_le hz (one_le_pow₀ hu))).trans
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) zz 2)
    dsimp [F] at l
    simp only [sub_self, zero_div, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at l
    convert l using 2 <;> ring

private lemma log_square {u y : ℝ} (hu : 1 ≤ u) (hy : 1 ≤ y) :
    |(Real.log y - Real.log u) ^ 2 - ((y - u) / u) ^ 2| ≤ 2*|y - u|^3 := by
  obtain ⟨lin, quad, _⟩ := log_expansion hu hy
  have add : |(Real.log y - Real.log u) + (y - u) / u| ≤ 2*|y - u| := by
    apply (abs_add_le ..).trans
    rw [abs_div, abs_of_nonneg (by linarith : 0 ≤ u)]
    linarith [div_le_self (abs_nonneg (y - u)) hu]
  rw [sq_sub_sq, abs_mul]
  have h := mul_le_mul quad add (abs_nonneg _) (sq_nonneg _)
  nlinarith only [h, sq_abs (y - u), congrArg (fun z : ℝ ↦ z*|y - u|) (sq_abs (y - u))]

private def rate (p : I) (n : ℕ) := Real.log (u p n) / d p

private def delta {n} (p : I) (w : W n) := D p n (K w n)

private def errorK {n} (p : I) (w : W n) := (K w n : ℝ) - rate p n

private def moment (p : I) (n j : ℕ) := E (n := n) p (fun w ↦ |delta p w|^j)

private def bias (p : I) (n : ℕ) := E (n := n) p (errorK p)

private def sqDev (p : I) (n : ℕ) := E (n := n) p (fun w ↦ errorK p w ^ 2)

private lemma mom2 {n} (p : I) (h : (p : ℝ) < 1) :
    moment p n 2 = a p ^ 3 * (n : ℝ) * (n - 1) / 2 := by
  simp only [moment, delta, sq_abs]
  exact centered2 p h le_rfl

private lemma mom4 {n} (p : I) (h : (p : ℝ) < 1) :
    moment p n 4 ≤ 4 * (n : ℝ) ^ 2 * bound p n ^ 4 := by
  unfold moment delta
  have eq (x : ℝ) : |x|^4 = x ^ 4 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, pow_mul, sq_abs]
  simp_rw [eq]
  exact centered4 p h le_rfl

private lemma mom0 (p : I) (n k) : 0 ≤ moment p n k :=
    sum_nonneg (fun _ _ ↦ mul_nonneg measureReal_nonneg (pow_nonneg (abs_nonneg _) _))

private lemma third_bound (p : I) (n) (t : ℝ) (hp : 0 < t) :
    moment p n 3 ≤ t * moment p n 4 + t⁻¹ * moment p n 2 := by
  unfold moment
  rw [← E_mul, ← E_mul, ← E_add]
  apply E_mono
  intro w
  let z := |delta p w|
  have nz : 0 ≤ z := abs_nonneg _
  change z ^ 3 ≤ t * z ^ 4 + t⁻¹ * z ^ 2
  have v := sq_nonneg (t * z - 1)
  have h := mul_nonneg v (sq_nonneg z)
  field_simp
  nlinarith [mul_nonneg (mul_nonneg hp.le (sq_nonneg z)) nz]

private lemma avg_center (p : I) {n} (h : (p : ℝ) < 1) : E (n := n) p (delta p) = 0 := by
  unfold delta D
  rw [E_sub, E_const, mean_Y p h le_rfl, sub_self]

private lemma log_K {n} (p : I) (w : W n) : Real.log (Y p (K w n)) = (K w n : ℝ) * d p := by
  simp [Y, d, Real.log_pow, Real.log_inv]

private lemma delta_bias {n} (p : I) (h : (p : ℝ) < 1) (hp : 0 < (p : ℝ)) :
    |d p * bias p n + moment p n 2 / (2 * (u p n) ^ 2)| ≤ moment p n 3 := by
  let U := u p n
  let F := fun w : W n ↦ Real.log (Y p (K w n)) - Real.log U - delta p w / U + (delta p w) ^ 2 /
      (2 * U ^ 2)
  have z := E_bound p F
  have bd : E p (fun w ↦ |F w|) ≤ moment p n 3 :=
      E_mono p (fun w ↦ (log_expansion (up_ge h n) (Y_ge h (K w n))).2.2)
  have eqF (w : W n) : F w = d p * errorK p w + (-U⁻¹ * delta p w + (2 *
      U ^ 2)⁻¹*|delta p w|^2) := by
    unfold F errorK rate
    rw [log_K, sq_abs]
    dsimp [U]
    have nz : d p ≠ 0 := neg_ne_zero.mpr (Real.log_neg (sub_pos.mpr h) (by linarith)).ne
    have uu := (lt_of_lt_of_le zero_lt_one (up_ge h n)).ne'
    field_simp
    ring
  apply le_trans _ (z.trans bd)
  apply le_of_eq
  congr 1
  simp_rw [show F = fun w ↦ _ from funext eqF]
  rw [E_add, E_mul, E_add, E_mul, E_mul, avg_center p h]
  unfold bias moment
  dsimp [U]
  ring

private lemma delta_square {n} (p : I) (h : (p : ℝ) < 1) (hp : 0 < (p : ℝ)) :
    |d p ^ 2 * sqDev p n - moment p n 2 / (u p n) ^ 2| ≤ 2 * moment p n 3 := by
  let U := u p n
  let F := fun w : W n ↦ (Real.log (Y p (K w n)) - Real.log U) ^ 2 - (delta p w / U) ^ 2
  have eqF (w : W n) : F w = (d p) ^ 2 * (errorK p w) ^ 2 - (U ^ 2)⁻¹*|delta p w|^2 := by
    unfold F errorK rate
    rw [log_K, sq_abs]
    dsimp [U]
    have nz : d p ≠ 0 := neg_ne_zero.mpr (Real.log_neg (sub_pos.mpr h) (by linarith)).ne
    have uu := (lt_of_lt_of_le zero_lt_one (up_ge h n)).ne'
    field_simp
  have z := E_bound p F
  have bd : E p (fun w ↦ |F w|) ≤ E p (fun w ↦ 2*|delta p w|^3) :=
      E_mono p (fun w ↦ log_square (up_ge h n) (Y_ge h (K w n)))
  rw [E_mul] at bd
  change _ ≤ 2 * moment p n 3 at bd
  apply le_trans _ (z.trans bd)
  apply le_of_eq
  congr 1
  rw [show F = fun w ↦ _ from funext eqF, E_sub, E_mul, E_mul]
  unfold sqDev moment
  dsimp [U]
  ring

section
variable (p : ℕ → I) {c : ℝ} (hc : 0 < c) (H : Tendsto (fun n : ℕ ↦ (n : ℝ) *
    (p n : ℝ)) atTop (𝓝 c))
include H

private lemma vanish : Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 0) := by
  have z := H.mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [mul_zero] at z
  apply z.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change (n : ℝ) * (p n : ℝ) * (1 / (n : ℝ)) = _
  field_simp
include hc

private lemma interior : ∀ᶠ n in atTop, 0 < (p n : ℝ) ∧ (p n : ℝ) < 1 := by
  filter_upwards [(tendsto_order.mp H).1 0 hc,
      (tendsto_order.mp (vanish p H)).2 1 zero_lt_one] with n v hi
  exact ⟨pos_of_mul_pos_right v (Nat.cast_nonneg _), hi⟩

private lemma na : Tendsto (fun n : ℕ ↦ (n : ℝ) * a (p n)) atTop (𝓝 c) := by
  have den := (tendsto_const_nhds (x := (1 : ℝ))).sub (vanish p H)
  have z := H.div den (by norm_num)
  norm_num only [sub_zero, div_one] at z
  apply z.congr'
  filter_upwards [interior p hc H] with n h
  change _ / (1 - (p n : ℝ)) = _
  unfold a q
  field_simp [(sub_pos.mpr h.2).ne']
  ring

private lemma nd : Tendsto (fun n : ℕ ↦ (n : ℝ) * d (p n)) atTop (𝓝 c) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' H (na p hc H) _ _ <;>
      filter_upwards [interior p hc H] with n h <;> apply mul_le_mul_of_nonneg_left _
      (Nat.cast_nonneg _)
  · have z := Real.log_le_sub_one_of_pos (sub_pos.mpr h.2)
    unfold d q
    linarith
  · have z := Real.one_sub_inv_le_log_of_pos (sub_pos.mpr h.2)
    unfold d a q
    linarith

private lemma U_lim : Tendsto (fun n ↦ u (p n) n) atTop (𝓝 (1 + c)) := by
  simpa [u, mul_comm] using (tendsto_const_nhds (x := (1 : ℝ))).add (na p hc H)

private lemma scaled_rate : Tendsto (fun n : ℕ ↦ rate (p n) n / n) atTop (𝓝 (Real.log (1 + c) /
    c)) := by
  have z := ((U_lim p hc H).log (by positivity)).div (nd p hc H) hc.ne'
  apply z.congr
  intro n
  unfold rate
  change Real.log _ / ((n : ℝ) * d (p n)) = _
  rw [mul_comm, ← div_div]

private lemma scaled_m2 : Tendsto (fun n : ℕ ↦ (n : ℝ) * moment (p n) n 2) atTop (𝓝 (c ^ 3 /
    2)) := by
  have z := (((na p hc H).pow 3).mul ((tendsto_const_nhds (x :=
      (1 : ℝ))).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)))).div_const 2
  rw [sub_zero, mul_one] at z
  apply z.congr'
  filter_upwards [interior p hc H, eventually_ge_atTop 1] with n h hn
  rw [mom2 _ h.2]
  change _ ^ 3 * (1 - 1 / (n : ℝ)) / 2 = _
  have pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

private lemma scaled_m3 : Tendsto (fun n : ℕ ↦ (n : ℝ) * moment (p n) n 3) atTop (𝓝 0) := by
  have bnd : Tendsto (fun n : ℕ ↦ (n : ℝ) * bound (p n) n) atTop (𝓝 (c * Real.exp c)) := by
    have z := (na p hc H).mul (Real.continuous_exp.continuousAt.tendsto.comp (na p hc H))
    apply z.congr
    intro n
    unfold bound
    change _ * Real.exp (_ * _) = _
    rw [mul_comm (n : ℝ) (a (p n))]
    ring
  have den : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have z := (((bnd.pow 4).const_mul 4).add (scaled_m2 p hc H)).mul den
  rw [mul_zero] at z
  apply squeeze_zero' _ _ z
  · exact Eventually.of_forall (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (mom0 ..))
  · filter_upwards [interior p hc H, eventually_ge_atTop 1] with n h hn
    have pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have sp := Real.sqrt_pos.mpr pos
    have sq := Real.sq_sqrt pos.le
    have tri := third_bound (p n) n (Real.sqrt n) sp
    have four := mom4 (n := n) (p n) h.2
    apply (mul_le_mul_of_nonneg_left tri pos.le).trans
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_left four sp.le) _) pos.le)
    apply le_of_eq
    field_simp
    linear_combination (norm := ring_nf) 4 * (n : ℝ) ^ 2 * bound (p n) n ^ 4 * sq

private lemma bias_lim : Tendsto (fun n ↦ bias (p n) n) atTop (𝓝 (-(c ^ 2) / (4 * (1 +
    c) ^ 2))) := by
  let f (n : ℕ) := (n : ℝ) * (d (p n) * bias (p n) n + moment (p n) n 2 / (2 * (u (p n) n) ^ 2))
  have zero : Tendsto f atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) _ (scaled_m3 p hc H)
    filter_upwards [interior p hc H] with n h
    unfold f
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (delta_bias (p n) h.2 h.1) (by positivity)
  have frac := (scaled_m2 p hc H).div (((U_lim p hc H).pow 2).const_mul 2) (by positivity)
  have z := (zero.sub frac).div (nd p hc H) hc.ne'
  rw [show (0 - c ^ 3 / 2 / (2 * (1 + c) ^ 2)) / c = -(c ^ 2) / (4 * (1 +
    c) ^ 2) by field_simp; ring] at z
  apply z.congr'
  filter_upwards [interior p hc H, eventually_ge_atTop 1] with n h hn
  change (f n - ((n : ℝ) * moment (p n) n 2) / (2 * (u (p n) n) ^ 2)) / (n * d (p n)) = bias (p n) n
  unfold f
  have dp : d (p n) ≠ 0 := neg_ne_zero.mpr (Real.log_neg (sub_pos.mpr h.2) (by linarith [h.1])).ne
  have np : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

private lemma sq_lim : Tendsto (fun n : ℕ ↦ sqDev (p n) n / n) atTop (𝓝 (c / (2 * (1 +
    c) ^ 2))) := by
  let f (n : ℕ) := (n : ℝ) * (d (p n) ^ 2 * sqDev (p n) n - moment (p n) n 2 / (u (p n) n) ^ 2)
  have zero : Tendsto f atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have z := (scaled_m3 p hc H).const_mul 2
    rw [mul_zero] at z
    apply squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) _ z
    filter_upwards [interior p hc H] with n h
    unfold f
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (delta_square (p n) h.2 h.1) (by positivity)
  have frac := (scaled_m2 p hc H).div ((U_lim p hc H).pow 2) (by positivity)
  have z := (zero.add frac).div ((nd p hc H).pow 2) (by positivity)
  rw [show (0 + c ^ 3 / 2 / (1 + c) ^ 2) / c ^ 2 = c / (2 * (1 + c) ^ 2) by field_simp; ring] at z
  apply z.congr'
  filter_upwards [interior p hc H, eventually_ge_atTop 1] with n h hn
  change (f n + ((n : ℝ) * moment (p n) n 2) / (u (p n) n) ^ 2) / (n * d (p n)) ^ 2 = _
  unfold f
  have dp : d (p n) ≠ 0 := neg_ne_zero.mpr (Real.log_neg (sub_pos.mpr h.2) (by linarith [h.1])).ne
  have np : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring
end

private def mK (n : ℕ) (p : I) := E (n := n) p (fun w ↦ (K w n : ℝ))

private def varK (n : ℕ) (p : I) := E (n := n) p (fun w ↦ ((K w n : ℝ) - mK n p) ^ 2)

private lemma mean_bias (n : ℕ) (p : I) : bias p n = mK n p - rate p n := by
  unfold bias errorK mK
  rw [E_sub, E_const]

private lemma var_sq (n : ℕ) (p : I) : varK n p = sqDev p n - (bias p n) ^ 2 := by
  have row (w : W n) : ((K w n : ℝ) - mK n p) ^ 2 = errorK p w ^ 2 + ((-2 * bias p n) * errorK p w +
      (bias p n) ^ 2) := by
    unfold errorK
    rw [mean_bias]
    ring
  unfold varK
  simp_rw [row]
  rw [E_add, E_add, E_mul, E_const]
  change _ + (-2 * bias p n * bias p n + bias p n ^ 2) = _
  change sqDev p n + (-2 * bias p n * bias p n + bias p n ^ 2) = _
  ring

private lemma density_split (n : ℕ) (p : I) (z : ℝ) :
    E (n := n) p (fun w ↦ ((K w n : ℝ) / n - z) ^ 2) = sqDev p n / (n : ℝ) ^ 2 + 2 * (rate p n /
    n - z) * (bias p n / n) + (rate p n / n - z) ^ 2 := by
  let c := rate p n / n - z
  have row (w : W n) : ((K w n : ℝ) / n - z) ^ 2 = ((n : ℝ) ^ 2)⁻¹ * errorK p w ^ 2 + (2 * c *
      (n : ℝ)⁻¹ * errorK p w + c ^ 2) := by
    unfold errorK c
    ring
  simp_rw [row]
  rw [E_add, E_mul, E_add, E_mul, E_const]
  unfold c sqDev bias
  ring

/-- **Binomial graph event probability.** The probability is under the base product Bernoulli law
on the two-element subsets of the ordered labels; no random priorities are drawn.

Source: Frieze–Karoński, *Introduction to Random Graphs*, Cambridge University Press, 2015,
[§1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=19) (not read; unverified). -/
public def probability {n} (p : I) (P : (Pair n → Bool) → Prop) :=
    (randomSubsetLaw (fun _ : Pair n ↦ p)).real {w | P w}

/-- **Expectation over graphs.** Integrate a real statistic against the same graph law.

Source: binomial graph model in Frieze–Karoński, *Introduction to Random Graphs*, Cambridge
University Press, 2015, [§1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=19) (not read;
unverified). -/
public def expectation {n} (p : I) (F : (Pair n → Bool) → ℝ) :=
    ∫ w, F w ∂randomSubsetLaw (fun _ : Pair n ↦ p)

private lemma exp_eq {n} (p : I) (F : W n → ℝ) : expectation p F = E p F := by
  unfold expectation E
  rw [integral_fintype Integrable.of_finite]
  rfl

/-- **Executable scan agrees with the graph observable.** The result is independent
of the chosen decision procedure for adjacency.

Source: first class of Frieze–Karoński, *Introduction to Random Graphs*, Cambridge University Press,
2015, [§7.4 greedy algorithm](https://www.math.cmu.edu/~af1p/Book.pdf#page=151) (not read;
unverified). -/
public theorem accepted_eq_scan {n} (w : Pair n → Bool) (t) [dec : DecidableRel (pairGraph w).Adj] :
    accepted w t = scan (pairGraph w) t := by
  change @scan _ _ (graphDec w) t = @scan _ _ dec t
  rw [Subsingleton.elim (graphDec w) dec]

/-- **Exact labeled greedy-set law.** Inside edges are forbidden. Each rejected
label must link to an earlier accepted label. Its factor depends on how many such
labels precede it, not just on the final size. The formula includes $p=0,1$.

Source: derived here for the first class of Frieze–Karoński, *Introduction to Random Graphs*,
Cambridge University Press, 2015, [§7.4](https://www.math.cmu.edu/~af1p/Book.pdf#page=151) (not
read; unverified). -/
public theorem labeled_set {n} (p : I) (S : Finset (Fin n)) :
    probability p (fun w ↦ accepted w n = S) = (1 - (p : ℝ)) ^ (S.card.choose 2) * ∏ i ∈ univ \ S,
    (1 - (1 - (p : ℝ)) ^ (S.filter (fun x ↦ x < i)).card) := by
  have z := atom p S (t := n) le_rfl
  rw [prefixN, prefixN] at z
  exact z

/-- **Revealed prefix graph.** Prescribe every edge whose two endpoints have
already been scanned. All edges with a later endpoint remain unobserved.

Source: exposure by independent edge rows in Frieze–Karoński, *Introduction to Random Graphs*,
Cambridge University Press, 2015, [§7.4](https://www.math.cmu.edu/~af1p/Book.pdf#page=151) (not
read; unverified). -/
public def prefixEvent {n} (b : Pair n → Bool) (t : ℕ) (w : Pair n → Bool) :=
  ∀ e : Pair n, (∀ x ∈ e.val, x.val < t) → w e = b e

private lemma inpast {n t} (e : Pair n) : e ∈ past n t ↔ ∀ x ∈ e.val, x.val < t := by
  unfold past pairsIn
  rw [mem_filter, and_iff_right (mem_univ _)]
  constructor
  · intro h x hx
    exact (in_before.mp (h hx)).2
  · intro h x hx
    exact in_before.mpr ⟨mem_univ _, h x hx⟩

/-- **Next acceptance given the entire revealed graph.** This is a joint-mass
identity, valid even for zero-mass prefix histories. On positive histories it gives
the conditional acceptance probability $(1-p)^{K_t}$.

Source: derived for Frieze–Karoński, *Introduction to Random Graphs*, Cambridge University Press,
2015, [§1.1 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=19) (not read; unverified). -/
public theorem prefix_transition {n t} (p : I) (l : t < n) (b : Pair n → Bool) :
    probability p (fun w ↦ prefixEvent b t w ∧ (⟨t, l⟩ : Fin n) ∈ accepted w (t + 1)) =
    probability p (prefixEvent b t) * (1 - (p : ℝ)) ^ (accepted b t).card := by
  let S := accepted b t
  let A := {w | prefixEvent b t w}
  let v : Fin n := ⟨t, l⟩
  have same {w} (h : w ∈ A) : accepted w t = S := agree w b t (fun e he ↦ h e ((inpast e).mp he))
  have out : v ∉ S := fun h ↦ lt_irrefl _ (old_lt b t h)
  have act {w} (h : w ∈ A) : v ∈ accepted w (t + 1) ↔ ok w S v := by
    rw [next l, same h]
    change (v ∈ if ok w S v then insert v S else S) ↔ ok w S v
    by_cases good : ok w S v <;> simp [good, out]
  have eq : {w | prefixEvent b t w ∧ v ∈ accepted w (t + 1)} = A ∩ {w | ok w S v} := by
    ext w
    exact and_congr_right (fun h ↦ act h)
  change (μ n p).real {w | prefixEvent b t w ∧ v ∈ accepted w (t + 1)} = _
  rw [eq]
  exact one_step p l S out A (fun w hw z h e he ↦ (h e ((inpast e).mpr he)).symm.trans (hw e he))

/-- **Odds of an edge.** For $p < 1$ the multiplicative counter has base $1+a$,
where $a=p/(1-p)$. The asymptotic statements use this only in the interior.

Source: exponential transform derived here for Frieze–Karoński, *Introduction to Random Graphs*,
Cambridge University Press, 2015, [§1.1 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=19) (not
read; unverified). -/
@[expose] public def odds (p : I) := (1 - (p : ℝ))⁻¹ - 1

/-- **Mean and variance of the transformed count.** With $Y_t=(1-p)^{-K_t}$ the
conditional drift is constant, even though individual acceptances are dependent.

Source: derived from the finite greedy scan in Frieze–Karoński, *Introduction to Random Graphs*,
Cambridge University Press, 2015, [§7.4](https://www.math.cmu.edu/~af1p/Book.pdf#page=151) (not
read; unverified). -/
public theorem counter_moments {n t} (p : I) (h : (p : ℝ) < 1) (lt : t ≤ n) :
    expectation p (fun w : Pair n → Bool ↦ ((1 - (p : ℝ))⁻¹) ^ (accepted w t).card) =
      1 + odds p * t ∧
    expectation p (fun w : Pair n → Bool ↦
      (((1 - (p : ℝ))⁻¹) ^ (accepted w t).card - (1 + odds p * t)) ^ 2) =
      odds p ^ 3 * (t : ℝ) * (t - 1) / 2 := by
  simp only [exp_eq]
  exact ⟨mean_Y p h lt, centered2 p h lt⟩

/-- **Mean greedy cardinality.** The set size, not the transformed counter or
number of independent sets, is the observable.

Source: the first class of Frieze–Karoński, *Introduction to Random Graphs*, Cambridge University
Press, 2015, [§7.4 algorithm](https://www.math.cmu.edu/~af1p/Book.pdf#page=151) (not read;
unverified). -/
public def meanSize (n : ℕ) (p : I) :=
    expectation p (fun w : Pair n → Bool ↦ ((accepted w n).card : ℝ))

/-- **Variance of the greedy cardinality.** Center at the true finite mean.

Source: defined here for the first class of Frieze–Karoński, *Introduction to Random Graphs*,
Cambridge University Press, 2015, [§7.4 class](https://www.math.cmu.edu/~af1p/Book.pdf#page=151)
(not read; unverified). -/
public def variance (n : ℕ) (p : I) :=
    expectation p (fun w : Pair n → Bool ↦ (((accepted w n).card : ℝ) - meanSize n p) ^ 2)

/-- **Finite logarithmic centering.** Take the logarithm of the exact counter mean,
then undo the change of scale. This is not the mean of the original count.

Source: derived here for Frieze–Karoński, *Introduction to Random Graphs*, Cambridge University
Press, 2015, [§1.1 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=19) (not read; unverified).
-/
public def centering (n : ℕ) (p : I) := Real.log (1 + odds p * n) / (-Real.log (1 - (p : ℝ)))

private lemma mean_eq (n) (p : I) : meanSize n p = mK n p := exp_eq ..

private lemma var_eq (n) (p : I) : variance n p = varK n p := by
  unfold variance
  rw [exp_eq, mean_eq]
  rfl

/-- **Sparse mean correction and variance constant.** Along every sequence with
$np_n\to c>0$, the bias about the finite logarithmic centering has a nonzero negative
limit. The variance of the original count grows linearly with the stated coefficient.

Source: derived for Frieze–Karoński, *Introduction to Random Graphs*, Cambridge University Press,
2015, [§1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=19) (not read; unverified) and its [§7.4
greedy rule](https://www.math.cmu.edu/~af1p/Book.pdf#page=151) (not read; unverified). -/
public theorem sparse_fluctuations (p : ℕ → I) {c : ℝ} (hc : 0 < c)
    (H : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n ↦ meanSize n (p n) - centering n (p n)) atTop
      (𝓝 (-(c ^ 2) / (4 * (1 + c) ^ 2))) ∧
    Tendsto (fun n : ℕ ↦ variance n (p n) / n) atTop (𝓝 (c / (2 * (1 + c) ^ 2))) := by
  have bi := bias_lim p hc H
  constructor
  · apply bi.congr
    intro n
    rw [mean_bias, mean_eq]
    rfl
  · have z := (sq_lim p hc H).sub ((bi.pow 2).mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)))
    rw [mul_zero, sub_zero] at z
    apply z.congr
    intro n
    rw [var_eq, var_sq]
    change _ / (n : ℝ) - _ * (1 / (n : ℝ)) = _
    ring

/-- **Sparse density in mean square.** The cardinality divided by $n$ converges in
mean square to $\log(1+c)/c$. This is not a maximum independent-set result or a CLT.

Source: derived for the greedy first class of Frieze–Karoński, *Introduction to Random Graphs*,
Cambridge University Press, 2015, [§7.4](https://www.math.cmu.edu/~af1p/Book.pdf#page=151) (not
read; unverified). -/
public theorem sparse_density (p : ℕ → I) {c : ℝ} (hc : 0 < c)
    (H : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ expectation (p n) (fun w : Pair n → Bool ↦
      (((accepted w n).card : ℝ) / n - Real.log (1 + c) / c) ^ 2)) atTop (𝓝 0) := by
  let z := Real.log (1 + c) / c
  have inv := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have sc := sq_lim p hc H
  have e := (scaled_rate p hc H).sub_const z
  change Tendsto _ _ (𝓝 (z - z)) at e
  rw [sub_self] at e
  have b := (bias_lim p hc H).mul inv
  have fin := ((sc.mul inv).add ((e.const_mul 2).mul b)).add (e.pow 2)
  norm_num at fin
  apply fin.congr
  intro n
  rw [exp_eq]
  change _ = E (p n) (fun w : W n ↦ ((K w n : ℝ) / n - z) ^ 2)
  rw [density_split]
  change (sqDev (p n) n / (n : ℝ) * (n : ℝ)⁻¹ + _) + _ = _
  ring

end MathlibExt.Probability.GreedyIndependentSetFluctuations
