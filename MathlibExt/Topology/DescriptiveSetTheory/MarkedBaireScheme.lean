/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.CantorScheme
import Mathlib.Tactic

/-! # Closed infinitely branching schemes with a prescribed branch point -/

public noncomputable section

open Filter Set Function Metric Topology TopologicalSpace PiNat

namespace PolishKernel

variable {X : Type*} [MetricSpace X]

private structure Node (X : Type*) where
  center : X
  rad : ℝ
  pos : 0 < rad

private noncomputable def greedy (c : X) (pick : Finset X → X) (n : ℕ) : X := by
  classical
  exact if n = 0 then c else pick (Finset.univ.image fun i : Fin n ↦ greedy c pick i.val)
termination_by n

private lemma children [CompleteSpace X] (bad : ∀ K : Set X, IsCompact K → interior K = ∅)
    (v : Node X) (cap : ℝ) (pos : 0 < cap) : ∃ kid : ℕ → Node X,
      (kid 0).center = v.center ∧
      (∀ i, closedBall (kid i).center (kid i).rad ⊆ ball v.center v.rad ∧ (kid i).rad ≤ cap) ∧
      ∃ ε > 0, ∀ i j, i ≠ j → ∀ p ∈ closedBall (kid i).center (kid i).rad,
        ∀ q ∈ closedBall (kid j).center (kid j).rad, ε ≤ dist p q := by
  classical
  let S := closedBall v.center (v.rad / 2)
  have nt : ¬ TotallyBounded S := by
    intro tb
    have ck := isCompact_iff_totallyBounded_isComplete.mpr ⟨tb, isClosed_closedBall.isComplete⟩
    have h : ball v.center (v.rad / 2) ⊆ interior S :=
      interior_maximal ball_subset_closedBall isOpen_ball
    exact (bad S ck ▸ h (mem_ball_self (half_pos v.pos)) : v.center ∈ (∅ : Set X)).elim
  rw [Metric.totallyBounded_iff] at nt; push Not at nt
  obtain ⟨δ, dp, no⟩ := nt
  -- No finite set of centers covers the smaller closed ball at this scale.
  have fresh (t : Finset X) : ∃ z ∈ S, ∀ x ∈ t, δ ≤ dist z x := by
    have m := no (t : Set X) t.finite_toSet
    obtain ⟨z, zs, miss⟩ := not_subset.mp m
    exact ⟨z, zs, fun x hx ↦ le_of_not_gt (fun h ↦ miss (mem_iUnion₂.mpr ⟨x, hx, h⟩))⟩
  choose pick inside far using fresh
  let f := greedy v.center pick
  have z : f 0 = v.center := by simp [f, greedy]
  have eq (n : ℕ) (np : n ≠ 0) : f n = pick (Finset.univ.image (fun i : Fin n ↦ f i.val)) := by
    change greedy _ _ n = _; rw [greedy]; simp [np, f]
  have fs (n) : f n ∈ S := by
    rcases eq_or_ne n 0 with rfl | ne
    · rw [z]; exact mem_closedBall_self (half_pos v.pos).le
    · rw [eq _ ne]; exact inside _
  have split {i j} (lt : i < j) : δ ≤ dist (f j) (f i) := by
    rw [eq j (by omega)]; exact far _ _ (Finset.mem_image.mpr ⟨⟨i, lt⟩, Finset.mem_univ _, rfl⟩)
  let r := min cap (min (v.rad / 4) (δ / 4))
  have rp : 0 < r := lt_min pos (lt_min (by linarith [v.pos]) (by linarith))
  have rv : r ≤ v.rad / 4 := (min_le_right ..).trans (min_le_left ..)
  have rd : r ≤ δ / 4 := (min_le_right ..).trans (min_le_right ..)
  refine ⟨fun i ↦ ⟨f i, r, rp⟩, z, fun i ↦ ⟨?_, min_le_left ..⟩, δ / 2, half_pos dp, ?_⟩
  · intro p hp; have h : dist (f i) v.center ≤ v.rad / 2 := fs i
    have h' : dist p (f i) ≤ r := hp
    change dist p v.center < v.rad; linarith [dist_triangle p (f i) v.center, v.pos]
  · intro i j ne p hp q hq; have d : δ ≤ dist (f i) (f j) := by
      rcases ne.lt_or_gt with lt | lt
      · rw [dist_comm]; exact split lt
      · exact split lt
    have l : dist (f i) p ≤ r := (dist_comm p (f i)) ▸ hp; have l' : dist q (f j) ≤ r := hq
    linarith [dist_triangle4 (f i) p q (f j)]

/-- **A closed Baire copy through a prescribed point in a complete metric space.**

Suppose every compact subset of a complete metric space has empty interior. In every
open neighborhood of a specified point there is a copy of Baire space, closed in the
ambient space, for which the constant zero sequence marks that very point.

Source: The marked construction is derived here. P. Lücke, L. Motto Ros and P. Schlicht,
[*The Hurewicz dichotomy for generalized Baire spaces*](https://arxiv.org/abs/1506.03364v2),
abstract only, for the classical dichotomy and not this localization. -/
theorem marked_scheme [CompleteSpace X] (bad : ∀ K : Set X, IsCompact K → interior K = ∅)
    (x : X) {U : Set X} (ou : IsOpen U) (xu : x ∈ U) : ∃ f : (ℕ → ℕ) → X,
      IsClosedEmbedding f ∧ f (fun _ ↦ 0) = x ∧ range f ⊆ U := by
  classical
  obtain ⟨r, rp, ru⟩ := Metric.isOpen_iff.mp ou x xu
  let cap (n : ℕ) := 1 / ((n : ℝ) + 1)
  choose kid zero nest sep using fun (v : Node X) (n : ℕ) ↦
    children bad v (cap n) (by dsimp [cap]; positivity)
  let tree : List ℕ → Node X := List.rec ⟨x, r, rp⟩ (fun i s v ↦ kid v (s.length + 1) i)
  let A (s : List ℕ) := closedBall (tree s).center (tree s).rad
  have anti : CantorScheme.ClosureAntitone A := fun s i ↦ by
    rw [(isClosed_closedBall (x := _) (ε := _)).closure_eq (s := A (i :: s))]
    exact (nest _ _ _).1.trans ball_subset_closedBall
  have short (a : ℕ → ℕ) (n : ℕ) : (tree (res a (n + 1))).rad ≤ cap (n + 1) := by
    rw [res_succ]; change (kid _ _ _).rad ≤ _
    simpa only [res_length] using (nest (tree (res a n)) ((res a n).length + 1) (a n)).2
  have van : CantorScheme.VanishingDiam A := by
    intro a; rw [ENNReal.tendsto_atTop_zero]; intro ε ep
    obtain ⟨η, _, yp, small⟩ := ENNReal.lt_iff_exists_real_btwn.mp ep
    have ηp : 0 < η := by simpa using yp
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos ηp)
    refine ⟨k + 1, fun n le ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    apply le_trans _ small.le; apply Metric.ediam_le; intro p hp q hq
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff ηp.le]
    have l : dist p (tree (res a (m + 1))).center ≤ _ := hp
    have l' : dist (tree (res a (m + 1))).center q ≤ (tree (res a (m + 1))).rad := by
      rw [dist_comm]; exact hq
    have b := short a m; have sk : cap (m + 1) ≤ 1 / ((k : ℝ) + 1) := by dsimp [cap]; gcongr; omega
    linarith [dist_triangle p (tree (res a (m + 1))).center q]
  have full := anti.map_of_vanishingDiam van (fun s ↦ ⟨_, mem_closedBall_self (tree s).pos.le⟩)
  let f (a : ℕ → ℕ) := (CantorScheme.inducedMap A).2 ⟨a, full ▸ mem_univ a⟩
  have mem (a : ℕ → ℕ) (n : ℕ) : f a ∈ A (res a n) :=
    CantorScheme.map_mem (A := A) ⟨a, full ▸ mem_univ a⟩ n
  have cf : Continuous f := van.map_continuous.comp (continuous_id.subtype_mk _)
  have dis : CantorScheme.Disjoint A := fun s i j ne ↦ disjoint_left.mpr fun p hi hj ↦ by
    obtain ⟨δ, pd, d⟩ := sep (tree s) (s.length + 1); have h := d i j ne p hi p hj
    rw [dist_self] at h; exact pd.not_ge h
  have inj : Injective f := fun a b e ↦ congrArg Subtype.val (dis.map_injective e)
  -- A convergent sequence of branch images stabilizes one prefix at a time:
  -- the separation used here depends on the already stabilized prefix.
  have closed : IsClosedMap f := by
    intro S sc; apply IsSeqClosed.isClosed; intro v y hv lim
    choose seq hs eq using hv
    have cy : CauchySeq (fun n ↦ f (seq n)) := by simpa only [eq] using lim.cauchySeq
    have stable (n : ℕ) : ∃ l : List ℕ, ∀ᶠ m in atTop, res (seq m) n = l := by
      induction n with
      | zero => exact ⟨[], Eventually.of_forall (fun _ ↦ rfl)⟩
      | succ n ih =>
        obtain ⟨s, evt⟩ := ih; obtain ⟨M, hm⟩ := eventually_atTop.mp evt
        obtain ⟨δ, pd, d⟩ := sep (tree s) (s.length + 1)
        obtain ⟨N, hn⟩ := Metric.cauchySeq_iff.mp cy δ pd
        let k := max M N
        refine ⟨(seq k n) :: s, eventually_atTop.mpr ⟨k, fun m mk ↦ ?_⟩⟩
        rw [res_succ, hm m ((le_max_left ..).trans mk)]
        congr 1; by_contra ne
        have one (t : ℕ) (le : M ≤ t) : f (seq t) ∈ A ((seq t n) :: s) := by
          have h := mem (seq t) (n + 1); rwa [res_succ, hm t le] at h
        exact (hn m ((le_max_right ..).trans mk) k (le_max_right ..)).not_ge
          (d _ _ ne _ (one _ ((le_max_left ..).trans mk)) _ (one _ (le_max_left ..)))
    have coords (i : ℕ) : ∃ z : ℕ, ∀ᶠ m in atTop, seq m i = z := by
      obtain ⟨l, hl⟩ := stable (i + 1); obtain ⟨M, hm⟩ := eventually_atTop.mp hl
      refine ⟨seq M i, eventually_atTop.mpr ⟨M, fun m le ↦ ?_⟩⟩
      exact (List.cons.inj ((hm m le).trans (hm M le_rfl).symm)).1
    choose a ha using coords
    have conv : Tendsto seq atTop (𝓝 a) :=
      tendsto_pi_nhds.mpr fun i ↦ tendsto_nhds_of_eventually_eq (ha i)
    have fl : Tendsto (f ∘ seq) atTop (𝓝 y) := by simpa only [Function.comp_def, eq] using lim
    exact ⟨a, sc.mem_of_tendsto conv (Eventually.of_forall hs),
      tendsto_nhds_unique (cf.continuousAt.tendsto.comp conv) fl⟩
  have c0 (n : ℕ) : (tree (res (fun _ ↦ 0) n)).center = x := by
    induction n with
    | zero => rfl
    | succ n ih => exact (zero ..).trans ih
  refine ⟨f, .of_continuous_injective_isClosedMap cf inj closed, ?_,
    fun y ⟨a, e⟩ ↦ e ▸ ru (?_ : f a ∈ ball x r)⟩
  · apply dist_le_zero.mp; by_contra! pos
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt pos
    have h := mem (fun _ ↦ 0) (k + 1); change dist _ _ ≤ _ at h; rw [c0] at h
    have s := short (fun _ ↦ 0) k
    have bound : cap (k + 1) ≤ cap k := by dsimp [cap]; gcongr; norm_num
    exact (h.trans (s.trans bound)).not_gt hk
  · exact (nest (tree []) 1 (a 0)).1 (mem a 1)

end PolishKernel
