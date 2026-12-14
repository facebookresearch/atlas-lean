/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Conditioning a weighted directed forest on a revealed branch

A parent map fixes its roots. Each other vertex supplies one directed edge and its row
weight; there is no edge weight for a root. Cutting a branch makes its nonterminal vertices
roots, not contracted vertices. In particular an unexposed edge entering the branch keeps
its original endpoint and weight.
-/

noncomputable section

namespace ProbabilityTheory.ForestBranch

open Finset Function MeasureTheory
open scoped NNReal ENNReal

variable {V : Type*} [DecidableEq V]

/-- **Parent maps for a forest with prescribed roots.** Every root is fixed and every
vertex reaches a root after finitely many applications of the parent map. The fixed points
at roots represent the absence of outgoing forest edges.

Source: J. Pitman and W. Tang, *Tree formulas, mean first passage times and Kemeny's constant
of a Markov chain*, [§1, pp. 2–3](https://arxiv.org/pdf/1603.09017v3#page=2). -/
@[expose] public def Rooted (R : Finset V) (f : V → V) : Prop :=
  (∀ x ∈ R, f x = x) ∧ ∀ x, ∃ k : ℕ, f^[k] x ∈ R

/-- **Cut a set of outgoing edges.** Make each vertex in $B$ a root and leave every other
parent unchanged. In particular edges entering $B$ are preserved.

Source: defined here to express the enlargement of the root set in Pitman and Tang,
[§5, pp. 20–21, (5.1)](https://arxiv.org/pdf/1603.09017v3#page=21). -/
@[expose] public def cut (B : Finset V) (f : V → V) (x : V) : V := if x ∈ B then x else f x

private def graft (B : Finset V) (g f : V → V) (x : V) : V := if x ∈ B then g x else f x

-- Follow unchanged edges until the enlarged boundary is hit. No stochastic assumption enters.
omit [DecidableEq V] in
private lemma hit_before {T : Finset V} {f h : V → V} (outside : ∀ x ∉ T, h x = f x)
    {x : V} {k : ℕ} (end_at : f^[k] x ∈ T) : ∃ j, h^[j] x ∈ T := by
  induction k generalizing x with
  | zero => exact ⟨0, end_at⟩
  | succ k ih =>
    by_cases hx : x ∈ T
    · exact ⟨0, hx⟩
    rw [iterate_succ_apply] at end_at
    obtain ⟨j, hj⟩ := ih end_at
    exact ⟨j + 1, by rw [iterate_succ_apply, outside _ hx]; exact hj⟩

private lemma cut_root {R B : Finset V} {f : V → V} (hf : Rooted R f) :
    Rooted (R ∪ B) (cut B f) := by
  refine ⟨?_, fun x ↦ ?_⟩
  · intro x hx; by_cases h : x ∈ B
    · simp [cut, h]
    · simp [cut, h, hf.1 _ ((mem_union.mp hx).resolve_right h)]
  · obtain ⟨k, hk⟩ := hf.2 x
    exact hit_before (fun y hy ↦ ite_eq_right (fun h ↦ hy (mem_union_right _ h)))
      (mem_union_left B hk)

private lemma glue_root {R B : Finset V} {g f : V → V} (sep : Disjoint R B)
    (target : ∀ x ∈ B, ∃ k : ℕ, (graft B g id)^[k] x ∈ R) (hf : Rooted (R ∪ B) f) :
    Rooted R (graft B g f) := by
  have keep (x : V) (h : x ∈ R) : graft B g f x = x := by
    rw [graft, ite_eq_right (disjoint_left.mp sep h), hf.1 x (mem_union_left _ h)]
  have follow {x : V} {k : ℕ} (end_at : (graft B g id)^[k] x ∈ R) :
      ∃ j, (graft B g f)^[j] x ∈ R := by
    induction k generalizing x with
    | zero => exact ⟨0, end_at⟩
    | succ k ih =>
      by_cases hx : x ∈ B
      · rw [iterate_succ_apply, graft, ite_eq_left hx] at end_at
        obtain ⟨j, hj⟩ := ih end_at
        exact ⟨j + 1, by rw [iterate_succ_apply, graft, ite_eq_left hx]; exact hj⟩
      · have fixed : (graft B g id) x = x := ite_eq_right hx
        rw [iterate_fixed fixed] at end_at; exact ⟨0, end_at⟩
  refine ⟨keep, fun x ↦ ?_⟩
  obtain ⟨k, hk⟩ := hf.2 x
  obtain ⟨j, hj⟩ := hit_before (h := graft B g f) (fun y hy ↦
    ite_eq_right (fun h ↦ hy (mem_union_right _ h))) hk
  rcases mem_union.mp hj with r | b
  · exact ⟨j, r⟩
  · obtain ⟨m, hm⟩ := target _ b
    obtain ⟨i, hi⟩ := follow hm
    exact ⟨i + j, by rw [iterate_add_apply]; exact hi⟩

/-- **Admissible revealed edges.** A prescription on a set $B$ disjoint from the roots is
admissible if following its edges, with all vertices outside $B$ held fixed, takes every
vertex of $B$ to an original root. It can specify a whole branch or several merging branches.

Source: defined here to extend the branch in Pitman and Tang,
[§5, pp. 20–21, (5.1)](https://arxiv.org/pdf/1603.09017v3#page=21), to a partial forest. -/
@[expose] public def Admissible (R B : Finset V) (g : V → V) : Prop := Disjoint R B ∧
  ∀ x ∈ B, ∃ k : ℕ, (fun y ↦ if y ∈ B then g y else y)^[k] x ∈ R

private abbrev agrees (B : Finset V) (g f : V → V) := ∀ x ∈ B, f x = g x

/-- **Cutting and restoring prescribed edges.** Cutting $B$ bijects forests rooted at $R$
that contain an admissible prescription with *all* forests rooted at $R\cup B$. The inverse
puts back the prescribed edges and changes no others.

Source: the explicit bijection is proved here for the branch factorization in Pitman and Tang,
[§5, pp. 20–21, (5.1)](https://arxiv.org/pdf/1603.09017v3#page=21). -/
public theorem cut_bijOn {R B : Finset V} {g : V → V} (h : Admissible R B g) :
    Set.BijOn (cut B) {f | Rooted R f ∧ ∀ x ∈ B, f x = g x} {f | Rooted (R ∪ B) f} := by
  have recover {f : V → V} (a : agrees B g f) : graft B g (cut B f) = f := by
    funext x; by_cases hx : x ∈ B <;> simp [graft, cut, hx, a]
  refine ⟨fun _ hf ↦ cut_root hf.1, fun f hf t ht e ↦ ?_, fun f hf ↦ ?_⟩
  · rw [← recover hf.2, ← recover ht.2, e]
  · refine ⟨graft B g f, ⟨glue_root h.1 h.2 hf, fun x hx ↦ ite_eq_left hx⟩, ?_⟩
    funext x; by_cases hx : x ∈ B
    · simp [cut, hx, hf.1 x (mem_union_right R hx)]
    · simp [cut, graft, hx]

private noncomputable def after {k : ℕ} (z : Fin (k + 1) ↪ V) (x : V) : V := by
  classical exact if h : ∃ i : Fin k, z i.castSucc = x then z h.choose.succ else x

private lemma after_at {k : ℕ} (z : Fin (k + 1) ↪ V) (i : Fin k) :
    after z (z i.castSucc) = z i.succ := by
  classical
  have h : ∃ j : Fin k, z j.castSucc = z i.castSucc := ⟨i, rfl⟩
  have eq : h.choose = i := Fin.castSucc_injective k (z.injective h.choose_spec)
  simp only [after, dite_eq_left h, eq]

private abbrev initial {k : ℕ} (z : Fin (k + 1) ↪ V) := univ.image (fun i : Fin k ↦ z i.castSucc)

private lemma path_ok {R : Finset V} {k : ℕ} (z : Fin (k + 1) ↪ V) (hr : z (Fin.last k) ∈ R)
    (outside : ∀ i : Fin k, z i.castSucc ∉ R) : Admissible R (initial z) (after z) := by
  have hx (i : Fin k) : z i.castSucc ∈ initial z := mem_image_of_mem _ (mem_univ i)
  let G := graft (initial z) (after z) id
  have next (i : Fin k) : G (z i.castSucc) = z i.succ := (ite_eq_left (hx i)).trans (after_at z i)
  have hit (i : Fin (k + 1)) : ∃ t : ℕ, G^[t] (z i) ∈ R := by
    induction i using Fin.reverseInduction with
    | last => exact ⟨0, hr⟩
    | cast i ih => obtain ⟨t, ht⟩ := ih; exact ⟨t + 1, by rwa [iterate_succ_apply, next]⟩
  constructor
  · apply disjoint_left.mpr; intro x hr hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact outside i hr
  · intro x hx; obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hit i.castSucc

private lemma path_event {k : ℕ} (z : Fin (k + 1) ↪ V) :
    {f : V → V | ∀ i : Fin k, f (z i.castSucc) = z i.succ} =
      {f | agrees (initial z) (after z) f} := by
  ext f; constructor
  · intro h x hx; obtain ⟨i, _, rfl⟩ := mem_image.mp hx; rw [after_at]; exact h i
  · intro h i; exact (h _ (mem_image_of_mem _ (mem_univ i))).trans (after_at z i)

variable [Fintype V]

/-- **Finite check for a rooted parent map.** Every orbit reaches a root in at most as many steps as
there are nonroot vertices. Conversely it suffices to check
this single iterate and that each root is fixed.

Source: the bounded criterion is derived here from the finite directed forests of Pitman
and Tang, [§1, pp. 2–3](https://arxiv.org/pdf/1603.09017v3#page=2). -/
public theorem rooted_iff_iterate (R : Finset V) (f : V → V) : Rooted R f ↔
    (∀ x ∈ R, f x = x) ∧ ∀ x, f^[Rᶜ.card] x ∈ R := by
  classical
  refine ⟨fun hf ↦ ⟨hf.1, fun x ↦ ?_⟩, fun hf ↦ ⟨hf.1, fun x ↦ ⟨_, hf.2 x⟩⟩⟩
  let k := Nat.find (hf.2 x)
  have hit : f^[k] x ∈ R := Nat.find_spec (hf.2 x)
  have earlier {i : ℕ} (h : i < k) : f^[i] x ∉ R := Nat.find_min (hf.2 x) h
  let visit (i : Fin k) : ↥(Rᶜ) := ⟨f^[i.val] x, mem_compl.mpr (earlier i.isLt)⟩
  have no_rep (i j : Fin k) (lt : i < j) (e : visit i = visit j) : False := by
    have E : f^[i.val] x = f^[j.val] x := congrArg Subtype.val e
    have H := congrArg (f^[k - j.val]) E
    simp only [← iterate_add_apply] at H; rw [Nat.sub_add_cancel j.isLt.le] at H
    have smaller : k - j.val + i.val < k := by have := j.isLt; change i.val < j.val at lt; omega
    exact earlier smaller (H ▸ hit)
  have inj : Injective visit := by
    intro i j e; rcases lt_trichotomy i j with l | eq | l
    · exact (no_rep i j l e).elim
    · exact eq
    · exact (no_rep j i l e.symm).elim
  have le : k ≤ Rᶜ.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective visit inj
  rw [← Nat.sub_add_cancel le, iterate_add_apply, iterate_fixed (hf.1 _ hit)]; exact hit

private def wt (w : V → V → ℝ≥0) (R : Finset V) (f : V → V) : ℝ≥0 := ∏ x ∈ Rᶜ, w x (f x)

private noncomputable def maps (R : Finset V) : Finset (V → V) := by
  classical exact univ.filter (Rooted R)

private lemma mem_maps (R : Finset V) (f : V → V) : f ∈ maps R ↔ Rooted R f := by
  classical simp [maps]

/-- **Rooted forest partition function.** Sum the edge-product weights over forests rooted
at $R$. A root has no outgoing weight. Weights need not be stochastic and may be zero.

Source: Pitman and Tang, [§1, pp. 2–3, (1.4)](https://arxiv.org/pdf/1603.09017v3#page=3),
for Markov transition weights. -/
@[expose] public noncomputable def partition (w : V → V → ℝ≥0) (R : Finset V) : ℝ≥0 :=
  ∑ f ∈ univ.filter (fun f : V → V ↦ (∀ x ∈ R, f x = x) ∧ ∀ x, f^[Rᶜ.card] x ∈ R),
    ∏ x ∈ Rᶜ, w x (f x)

private lemma partition_sum (w : V → V → ℝ≥0) (R : Finset V) :
    partition w R = ∑ f ∈ maps R, wt w R f := by
  classical unfold partition maps wt; simp_rw [rooted_iff_iterate]

private lemma weight_split (w : V → V → ℝ≥0) {R B : Finset V} (sep : Disjoint R B)
    {g f : V → V} (a : agrees B g f) :
    wt w R f = (∏ x ∈ B, w x (g x)) * wt w (R ∪ B) (cut B f) := by
  have e : Rᶜ = B ∪ (R ∪ B)ᶜ := by
    ext x; simp only [mem_compl, mem_union]; grind [disjoint_left.mp sep]
  have d : Disjoint B (R ∪ B)ᶜ :=
    disjoint_left.mpr (fun x hx hc ↦ (mem_compl.mp hc) (mem_union_right R hx))
  unfold wt; rw [e, prod_union d]
  congr 1
  · exact prod_congr rfl (fun x hx ↦ congrArg (w x) (a x hx))
  · apply prod_congr rfl; intro x hx
    simp [cut, show x ∉ B from fun hb ↦ (mem_compl.mp hx) (mem_union_right R hb)]

-- The unnormalized identity remains valid for impossible prescriptions and zero partition sums.
open scoped Classical in
private lemma split_sum (w : V → V → ℝ≥0) {R B : Finset V} {g : V → V} (h : Admissible R B g)
    (E : Set (V → V)) :
    ∑ f ∈ (maps R).filter (fun f ↦ agrees B g f ∧ cut B f ∈ E), wt w R f =
      (∏ x ∈ B, w x (g x)) * ∑ f ∈ (maps (R ∪ B)).filter (· ∈ E), wt w (R ∪ B) f := by
  classical
  rw [mul_sum]; apply sum_nbij (cut B)
  · intro f hf; obtain ⟨r, _, e⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨mem_maps _ _ |>.2 (cut_root ((mem_maps _ _).1 r)), e⟩
  · intro f hf f' hf' he
    exact (cut_bijOn h).2.1 ⟨(mem_maps _ _).1 (mem_filter.mp hf).1, (mem_filter.mp hf).2.1⟩
      ⟨(mem_maps _ _).1 (mem_filter.mp hf').1, (mem_filter.mp hf').2.1⟩ he
  · intro t ht; obtain ⟨r, e⟩ := mem_filter.mp ht
    obtain ⟨f, ⟨hf, ha⟩, eq⟩ := (cut_bijOn h).2.2 ((mem_maps _ _).1 r)
    exact ⟨f, mem_filter.mpr ⟨(mem_maps _ _).2 hf, ha, eq ▸ e⟩, eq⟩
  · intro f hf; exact weight_split w h.1 (mem_filter.mp hf).2.1

/-- **Positive forest partition function.** The weighted forest law can be normalized
exactly when there is at least one rooted parent map whose every nonroot edge has positive
weight. The weights on fixed root coordinates do not affect this test.

Source: Pitman and Tang, §1, (1.4), pp. 2–3 and
[§5, Proposition 5.1, p. 19](https://arxiv.org/pdf/1603.09017v3#page=19).
The positive-edge witness is the finite nonnegative-weight interpretation. -/
public theorem partition_pos_iff (w : V → V → ℝ≥0) (R : Finset V) :
    0 < partition w R ↔ ∃ f : V → V, Rooted R f ∧ ∀ x ∉ R, 0 < w x (f x) := by
  classical
  rw [partition_sum, Finset.sum_pos_iff]
  simp only [mem_maps, wt, pos_iff_ne_zero, Finset.prod_ne_zero_iff, mem_compl]

/-- **Every vertex a root.** The partition function equals one when no outgoing edges remain.

Source: Pitman and Tang,
[§5, p. 21, immediately after (5.1)](https://arxiv.org/pdf/1603.09017v3#page=21).
-/
public theorem partition_univ (w : V → V → ℝ≥0) : partition w univ = 1 := by
  classical
  have eq : maps (univ : Finset V) = {id} := by
    ext f; rw [mem_maps, mem_singleton]; constructor
    · intro h; exact funext fun x ↦ h.1 x (mem_univ _)
    · rintro rfl; exact ⟨fun _ _ ↦ rfl, fun _ ↦ ⟨0, mem_univ _⟩⟩
  rw [partition_sum, eq]; simp [wt]

/-- **Partition function with one free vertex.** If $v$ is the sole nonroot vertex, the
partition function is the total weight from $v$ to vertices different from $v$. A self-loop
at the free vertex contributes nothing, even if it has positive weight.

Source: the one-free-vertex case of the forest sum in Pitman and Tang,
[§1, (1.4), pp. 2–3](https://arxiv.org/pdf/1603.09017v3#page=3). -/
public theorem partition_one_free (w : V → V → ℝ≥0) (v : V) :
    partition w ({v} : Finset V)ᶜ = ∑ a ∈ univ.erase v, w v a := by
  classical
  let R := ({v} : Finset V)ᶜ
  have fixed (f : V → V) (hf : Rooted R f) : f v ≠ v := by
    intro hv; obtain ⟨k, h⟩ := hf.2 v; rw [iterate_fixed hv] at h
    exact (mem_compl.mp h) (mem_singleton_self v)
  let put (a : V) := Function.update id v a
  have ok (a : V) (ha : a ≠ v) : Rooted R (put a) := by
    have far (x : V) (hx : x ≠ v) : put a x = x := Function.update_of_ne hx ..
    refine ⟨fun x hx ↦ far x (by simpa [R] using hx), fun x ↦ ?_⟩
    by_cases e : x = v
    · subst x; exact ⟨1, by simpa [R, put] using ha⟩
    · exact ⟨0, by simpa [R] using e⟩
  rw [partition_sum]; apply sum_nbij' (fun f ↦ f v) put
  · intro f hf; simpa using fixed _ ((mem_maps _ _).mp hf)
  · intro a ha; exact (mem_maps _ _).mpr (ok a (ne_of_mem_erase ha))
  · intro f hf; ext x; by_cases hx : x = v
    · simp [put, hx]
    · exact (Function.update_of_ne hx ..).trans (((mem_maps _ _).mp hf).1 x (by simp [hx])).symm
  · intro a _; exact Function.update_self ..
  · intro f _; simp [wt]

variable [MeasurableSpace V] [MeasurableSingletonClass V]

/-- **Probability law of a weighted directed forest.** Give each rooted forest probability
proportional to its edge product. This measure is zero when the partition function vanishes;
otherwise it is a probability measure, including for the empty forest with every vertex a root.

Source: Pitman and Tang, [§5, Proposition 5.1, p. 19](https://arxiv.org/pdf/1603.09017v3#page=19),
for the distribution from stochastic rows. Arbitrary nonnegative weights are used here. -/
public noncomputable def law (w : V → V → ℝ≥0) (R : Finset V) : Measure (V → V) :=
  ∑ f ∈ maps R, ((wt w R f / partition w R : ℝ≥0) : ℝ≥0∞) • Measure.dirac f

private noncomputable def eventSum (w : V → V → ℝ≥0) (R : Finset V) (E : Set (V → V)) : ℝ≥0 := by
  classical exact ∑ f ∈ (maps R).filter (· ∈ E), wt w R f

private lemma law_apply (w : V → V → ℝ≥0) (R : Finset V) (E : Set (V → V)) :
    law w R E = ((eventSum w R E / partition w R : ℝ≥0) : ℝ≥0∞) := by
  classical
  simp only [law, sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ E.to_countable.measurableSet]
  unfold eventSum; rw [Finset.sum_div, ENNReal.ofNNReal_finsetSum, sum_filter]
  apply sum_congr rfl
  intro f _; by_cases he : f ∈ E <;> simp [he]

/-- **When the forest law has total mass one.** The normalized forest measure is a
probability measure exactly when the forest partition function is positive.

Source: Pitman and Tang, [§5, Proposition 5.1, p. 19](https://arxiv.org/pdf/1603.09017v3#page=19),
for the positivity criterion in the Markov setting. -/
public theorem law_probability_iff (w : V → V → ℝ≥0) (R : Finset V) :
    IsProbabilityMeasure (law w R) ↔ 0 < partition w R := by
  rw [isProbabilityMeasure_iff, law_apply]; classical
  have E : eventSum w R Set.univ = partition w R := by simp [eventSum, partition_sum]
  rw [E]; by_cases h : partition w R = 0 <;> simp [h, pos_iff_ne_zero]

private lemma joint_apply (w : V → V → ℝ≥0) {R B : Finset V} {g : V → V} (h : Admissible R B g)
    (E : Set (V → V)) : law w R ({f | agrees B g f} ∩ cut B ⁻¹' E) =
      (((∏ x ∈ B, w x (g x)) * eventSum w (R ∪ B) E / partition w R : ℝ≥0) : ℝ≥0∞) := by
  rw [law_apply]; congr 2; classical
  simpa only [eventSum, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage] using
    split_sum w h E

/-- **Mass of a prescribed partial forest.** For an admissible prescription on $B$, the event
mass is its edge product times $Z(R\cup B)/Z(R)$. This is a probability if $Z(R)>0$;
when $Z(R)=0$ the measure and the displayed quotient are zero.

Source: Pitman and Tang, [§5, pp. 20–21, (5.1)](https://arxiv.org/pdf/1603.09017v3#page=21),
for the simple branch; the numerator includes every nonterminal vertex. The partial-forest
statement is proved here. -/
public theorem agreement_probability (w : V → V → ℝ≥0) {R B : Finset V} {g : V → V}
    (h : Admissible R B g) : law w R {f | ∀ x ∈ B, f x = g x} =
      (((∏ x ∈ B, w x (g x)) * partition w (R ∪ B) / partition w R : ℝ≥0) : ℝ≥0∞) := by
  simpa [eventSum, partition_sum, agrees] using joint_apply w h Set.univ

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
private lemma eventSum_le (w : V → V → ℝ≥0) (R : Finset V) (E : Set (V → V)) :
    eventSum w R E ≤ partition w R := by
  classical
  rw [partition_sum]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ ↦ zero_le)

private lemma factor (w : V → V → ℝ≥0) {R B : Finset V} {g : V → V} (h : Admissible R B g)
    (E : Set (V → V)) : law w R ({f | agrees B g f} ∩ cut B ⁻¹' E) =
      law w R {f | agrees B g f} * law w (R ∪ B) E := by
  rw [joint_apply w h, agreement_probability w h, law_apply, ← ENNReal.coe_mul]; congr 1
  by_cases hb : partition w (R ∪ B) = 0
  · have z : eventSum w (R ∪ B) E = 0 := nonpos_iff_eq_zero.mp ((eventSum_le _ _ _).trans_eq hb)
    simp [z, hb]
  by_cases hr : partition w R = 0
  · simp [hr]
  field_simp [hr, hb]

/-- **Conditional law after cutting revealed edges.** Condition a forest rooted at $R$ on
positive-probability agreement with an admissible prescription on $B$. After deleting
these edges the *entire remaining parent map* has the forest law rooted at $R\cup B$.

Source: derived here from the branch factorization in Pitman and Tang,
[§5, pp. 20–21, (5.1)](https://arxiv.org/pdf/1603.09017v3#page=21). -/
public theorem map_cut_cond (w : V → V → ℝ≥0) {R B : Finset V} {g : V → V}
    (h : Admissible R B g) (pos : law w R {f | ∀ x ∈ B, f x = g x} ≠ 0) :
    ((law w R)[|{f | ∀ x ∈ B, f x = g x}]).map (cut B) = law w (R ∪ B) := by
  ext E hE
  rw [Measure.map_apply (measurable_of_countable _) hE,
    cond_apply (Set.to_countable _).measurableSet, factor w h, ← mul_assoc,
    ENNReal.inv_mul_cancel pos (by rw [law_apply]; exact ENNReal.coe_ne_top), one_mul]

/-- **Probability and residual law of a simple branch.** Let $z_0,\ldots,z_k$ be distinct,
with only $z_k$ in the root set. If $Z(R)>0$, the probability of this branch is its
edge product times the partition function with $z_0,\ldots,z_{k-1}$ added as roots,
divided by the original partition function. Conditional on this branch, if it has positive
probability, cutting its edges gives the enlarged-root law. If $Z(R)=0$ the event mass
is zero and no conditional probability is asserted.

Source: Pitman and Tang, [§5, pp. 19–21, (5.1)](https://arxiv.org/pdf/1603.09017v3#page=21),
for Markov weights. In arXiv v3 the last numerator in (5.1) is printed as $w(R_{K-1})$;
with the root sets defined there, (1.7) gives $w(R_K)$. The conditional law follows here
by cutting and restoring the prescribed edges. -/
public theorem branch_probability_and_cut (w : V → V → ℝ≥0) (R : Finset V) {k : ℕ}
    (z : Fin (k + 1) ↪ V) (hr : z (Fin.last k) ∈ R) (outside : ∀ i : Fin k, z i.castSucc ∉ R) :
    let B := univ.image (fun i : Fin k ↦ z i.castSucc)
    let A := {f : V → V | ∀ i : Fin k, f (z i.castSucc) = z i.succ}
    law w R A = (((∏ i : Fin k, w (z i.castSucc) (z i.succ)) * partition w (R ∪ B) /
      partition w R : ℝ≥0) : ℝ≥0∞) ∧
      (law w R A ≠ 0 → ((law w R)[|A]).map (cut B) = law w (R ∪ B)) := by
  dsimp only; rw [path_event]
  have ok := path_ok z hr outside
  refine ⟨?_, map_cut_cond w ok⟩
  rw [agreement_probability w ok]; congr 3
  rw [show initial z = univ.image (fun i : Fin k ↦ z i.castSucc) from rfl,
    prod_image (g := fun i : Fin k ↦ z i.castSucc)
      (fun _ _ _ _ e ↦ Fin.castSucc_injective k (z.injective e))]
  exact prod_congr rfl (fun i _ ↦ congrArg _ (after_at z i))

/-- **When a branch prescription is observable.** An admissible prescription has positive
probability if and only if all of its edges have positive weights and the enlarged-root
forest partition function is positive. The original law need not be assumed normalizable.

Source: derived here from the edge-product law in Pitman and Tang,
[§5, Proposition 5.1 and (5.1), pp. 19–21](https://arxiv.org/pdf/1603.09017v3#page=21). -/
public theorem agreement_pos_iff (w : V → V → ℝ≥0) {R B : Finset V} {g : V → V}
    (h : Admissible R B g) :
    0 < law w R {f | ∀ x ∈ B, f x = g x} ↔ (∀ x ∈ B, 0 < w x (g x)) ∧ 0 < partition w (R ∪ B) := by
  let e := ∏ x ∈ B, w x (g x)
  have bound : e * partition w (R ∪ B) ≤ partition w R := by
    have H := split_sum w h Set.univ
    have eq : eventSum w R {f | agrees B g f} = e * partition w (R ∪ B) := by
      classical simpa [eventSum, partition_sum, e] using H
    exact eq ▸ eventSum_le _ _ _
  rw [agreement_probability w h, ENNReal.coe_pos]
  change 0 < e * partition w (R ∪ B) / partition w R ↔ _
  have pos : 0 < e ↔ ∀ x ∈ B, 0 < w x (g x) := by
    simp only [e, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  constructor
  · intro hp
    have P : e * partition w (R ∪ B) ≠ 0 := fun z ↦ hp.ne' (by simp [z])
    rcases mul_ne_zero_iff.mp P with ⟨he, hb⟩
    exact ⟨pos.mp (pos_iff_ne_zero.mpr he), pos_iff_ne_zero.mpr hb⟩
  · rintro ⟨he, hb⟩; have ep := mul_pos (pos.mpr he) hb; exact div_pos ep (ep.trans_le bound)

private lemma map_cut_cond_family_separated {ι : Type*} (w : V → V → ℝ≥0)
    (R B : Finset V) (s : Finset ι)
    (g : ι → V → V) (valid : ∀ i ∈ s, Admissible R B (g i))
    (apart : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ x ∈ B, g i x ≠ g j x) :
    let A := ⋃ i ∈ s, {f : V → V | ∀ x ∈ B, f x = g i x}
    law w R A ≠ 0 → ((law w R)[|A]).map (cut B) = law w (R ∪ B) := by
  classical
  let D (i : ι) := {f | agrees B (g i) f}
  let A := ⋃ i ∈ s, D i
  have dis : Set.PairwiseDisjoint (s : Set ι) D := by
    intro i hi j hj h; obtain ⟨x, hx, ne⟩ := apart i hi j hj h
    exact Set.disjoint_left.mpr (fun f ha hb ↦ ne ((ha x hx).symm.trans (hb x hx)))
  have sumD : law w R A = ∑ i ∈ s, law w R (D i) :=
    measure_biUnion_finset dis (fun _ _ ↦ (Set.to_countable _).measurableSet)
  change law w R A ≠ 0 → _
  intro pos
  ext E hE
  change ((law w R)[|A]).map (cut B) E = _
  rw [Measure.map_apply (measurable_of_countable _) hE,
    cond_apply (Set.to_countable _).measurableSet]
  have distr : A ∩ cut B ⁻¹' E = ⋃ i ∈ s, (D i ∩ cut B ⁻¹' E) := by ext; simp [A]; grind
  have pd : Set.PairwiseDisjoint (s : Set ι) (fun i ↦ D i ∩ cut B ⁻¹' E) :=
    fun i hi j hj ne ↦ (dis hi hj ne).mono Set.inter_subset_left Set.inter_subset_left
  rw [distr, measure_biUnion_finset pd (fun _ _ ↦ (Set.to_countable _).measurableSet)]
  rw [sum_congr rfl (fun i hi ↦ factor w (valid i hi) E), ← sum_mul, ← sumD, ← mul_assoc,
    ENNReal.inv_mul_cancel pos (by rw [law_apply]; exact ENNReal.coe_ne_top), one_mul]

/-- **Condition on a family of branch prescriptions without observing which occurred.**
Suppose finitely many admissible prescriptions use the same revealed vertices $B$. They
may repeat the same edge choices. If their union has positive mass, cutting
$B$ conditional on that union still gives the full forest law rooted at $R\cup B$.
In particular, forgetting the order of the exposed edges does not bias the remaining forest.

Source: derived here for the weighted forest law of Pitman and Tang,
[§5, Proposition 5.1, p. 19 and (5.1), p. 21](https://arxiv.org/pdf/1603.09017v3#page=21). -/
public theorem map_cut_cond_family {ι : Type*} (w : V → V → ℝ≥0) (R B : Finset V) (s : Finset ι)
    (g : ι → V → V) (valid : ∀ i ∈ s, Admissible R B (g i)) :
    let A := ⋃ i ∈ s, {f : V → V | ∀ x ∈ B, f x = g i x}
    law w R A ≠ 0 → ((law w R)[|A]).map (cut B) = law w (R ∪ B) := by
  classical
  let key (i : ι) : B → V := fun x ↦ g i x
  obtain ⟨u, sub, inj, image⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
    (s : Set ι) (s.image key) (f := key) (by
      rintro _ hx; obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact ⟨i, hi, rfl⟩)
  have apart : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → ∃ x ∈ B, g i x ≠ g j x := by
    intro i hi j hj ne; by_contra! same
    exact ne (inj hi hj (funext fun x ↦ same x.val x.prop))
  have eq : (⋃ i ∈ s, {f : V → V | ∀ x ∈ B, f x = g i x}) =
      ⋃ i ∈ u, {f : V → V | ∀ x ∈ B, f x = g i x} := by
    ext f; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, hi, agree⟩
      obtain ⟨j, hj, e⟩ := mem_image.mp (image ▸ mem_image_of_mem key hi : key i ∈ u.image key)
      exact ⟨j, hj, fun x hx ↦ (agree x hx).trans (congrFun e ⟨x, hx⟩).symm⟩
    · rintro ⟨i, hi, agree⟩; exact ⟨i, sub hi, agree⟩
  dsimp only; rw [eq]
  exact map_cut_cond_family_separated w R B u g (fun i hi ↦ valid i (sub hi)) apart

/-- **Single forest probability.** A rooted parent map has probability equal to its
nonroot edge product divided by the partition function. A parent map containing a cycle
outside the roots, or failing to fix a root, has probability zero.

Source: Pitman and Tang, [§5, Proposition 5.1, p. 19](https://arxiv.org/pdf/1603.09017v3#page=19),
for stochastic rows with a positive partition function. -/
public theorem law_singleton (w : V → V → ℝ≥0) (R : Finset V) (f : V → V) :
    (Rooted R f → law w R {f} = (((∏ x ∈ Rᶜ, w x (f x)) / partition w R : ℝ≥0) : ℝ≥0∞)) ∧
    (¬ Rooted R f → law w R {f} = 0) := by
  classical
  rw [law_apply]; unfold eventSum; simp only [Set.mem_singleton_iff, filter_eq']
  constructor <;> intro hf
  · simp [mem_maps, hf, wt]
  · simp [mem_maps, hf]

end ProbabilityTheory.ForestBranch
