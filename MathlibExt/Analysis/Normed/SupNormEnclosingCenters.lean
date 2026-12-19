/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Smallest enclosing balls for the coordinate supremum norm

The set of enclosing centers at a fixed radius is a box obtained from the coordinate
extrema. The midpoint of the bounding box realizes half the diameter as an enclosing radius,
and is a nonexpansive choice of center under Hausdorff perturbations. No assumption that
the set contains its coordinate extrema is necessary.
-/

public section

open Set Metric Bornology

namespace SupNormEnclosingCenters

variable {ι : Type*}
local notation "lo" => fun (S : Set (ι → ℝ)) (i : ι) => sInf ((Function.eval i) '' S)
local notation "hi" => fun (S : Set (ι → ℝ)) (i : ι) => sSup ((Function.eval i) '' S)

/-- **Coordinate midpoint of a bounding box.**
For a nonempty bounded set $S\subseteq\mathbb R^I$, this vector has $i$th coordinate equal
to the average of the infimum and supremum of the $i$th coordinates of points of $S$.

Source: proved here. -/
@[expose] noncomputable def center (S : Set (ι → ℝ)) (i : ι) : ℝ := (lo S i + hi S i) / 2

variable {S T : Set (ι → ℝ)}

private theorem bounds (hb : IsBounded S) (i : ι) :
    BddBelow ((Function.eval i) '' S) ∧ BddAbove ((Function.eval i) '' S) :=
  isBounded_iff_bddBelow_bddAbove.mp (hb.image_eval i)

private theorem between (hb : IsBounded S) {x : ι → ℝ} (hx : x ∈ S) (i : ι) :
    lo S i ≤ x i ∧ x i ≤ hi S i :=
  ⟨csInf_le (bounds hb i).1 (mem_image_of_mem _ hx),
    le_csSup (bounds hb i).2 (mem_image_of_mem _ hx)⟩

variable [Fintype ι]

/-- **All sup-norm ball centers at a prescribed radius.**
Let $S$ be nonempty and bounded in a finite real coordinate space. Write $l_i$ and $u_i$
for the infimum and supremum of its $i$th coordinate. For $r\ge0$ and a point $c$,
the closed sup-norm ball about $c$ of radius $r$ contains $S$ if and only if
$u_i-r\le c_i\le l_i+r$ for every $i$.

Source: proved here. -/
theorem encloses_iff (hs : S.Nonempty) (hb : IsBounded S) {r : ℝ} (hr : 0 ≤ r) (c : ι → ℝ) :
    S ⊆ closedBall c r ↔ ∀ i, c i ∈ Icc (hi S i - r) (lo S i + r) := by
  constructor
  · intro h i
    have hext (x : ι → ℝ) (hx : x ∈ S) : |x i - c i| ≤ r := by
      rw [← Real.dist_eq]; exact (dist_le_pi_dist x c i).trans (h hx)
    have hhi : hi S i ≤ c i + r := csSup_le (hs.image _) (by
      rintro _ ⟨x, hx, rfl⟩; change x i ≤ c i + r; linarith [(abs_le.mp (hext x hx)).2])
    have hlo : c i - r ≤ lo S i := le_csInf (hs.image _) (by
      rintro _ ⟨x, hx, rfl⟩; change c i - r ≤ x i; linarith [(abs_le.mp (hext x hx)).1])
    exact ⟨by linarith, by linarith⟩
  · intro h x hx; apply (dist_pi_le_iff hr).mpr; intro i
    rw [Real.dist_eq, abs_le]; obtain ⟨hl, hu⟩ := between hb hx i
    constructor <;> linarith [(h i).1, (h i).2]

private theorem width (hs : S.Nonempty) (hb : IsBounded S) (i : ι) : hi S i ≤ lo S i + diam S := by
  apply csSup_le (hs.image _); rintro _ ⟨x, hx, rfl⟩; change x i ≤ _
  apply sub_le_iff_le_add.mp; apply le_csInf (hs.image _); rintro _ ⟨y, hy, rfl⟩
  have h := (dist_le_pi_dist x y i).trans (dist_le_diam_of_mem hb hx hy)
  rw [Real.dist_eq] at h; change x i - diam S ≤ y i; linarith [(abs_le.mp h).2]

/-- **Half the diameter is the optimal enclosing sup-norm radius.**
For a nonempty bounded subset $S$ of a finite real coordinate space, its canonical bounding-box
midpoint encloses $S$ in a closed sup-norm ball of radius $\operatorname{diam}(S)/2$.
This is the least radius of any closed ball containing $S$.

Source: proved here. -/
theorem least_radius (hs : S.Nonempty) (hb : IsBounded S) :
    S ⊆ closedBall (center S) (diam S / 2) ∧
      IsLeast {r : ℝ | ∃ c : ι → ℝ, S ⊆ closedBall c r} (diam S / 2) := by
  have h := (encloses_iff hs hb (r := diam S / 2) (by positivity) (center S)).mpr (fun i => by
    dsimp only [center]; constructor <;> linarith [width hs hb i])
  refine ⟨h, ⟨center S, h⟩, ?_⟩
  rintro r ⟨c, hc⟩; obtain ⟨x, hx⟩ := hs
  have hr : 0 ≤ r := dist_nonneg.trans (hc hx)
  have hd := diam_le_of_subset_closedBall hr hc
  linarith

/-- **Exactly when the smallest enclosing sup-norm ball has a unique center.**
Let $S$ be a nonempty bounded subset of a finite real coordinate space. There is a unique
center of an enclosing ball of radius $\operatorname{diam}(S)/2$ if and only if the range
of every coordinate has width equal to $\operatorname{diam}(S)$, where width is the
supremum minus the infimum.

Source: proved here. -/
theorem unique_center_iff (hs : S.Nonempty) (hb : IsBounded S) :
    (∃! c : ι → ℝ, S ⊆ closedBall c (diam S / 2)) ↔ ∀ i, hi S i - lo S i = diam S := by
  let r := diam S / 2
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hw (i : ι) : hi S i - r ≤ lo S i + r := by dsimp [r]; linarith [width hs hb i]
  constructor
  · rintro ⟨c, -, hu⟩
    have ha := hu (fun i => hi S i - r)
      ((encloses_iff hs hb hr _).mpr fun i => ⟨le_rfl, hw i⟩)
    have hB := hu (fun i => lo S i + r)
      ((encloses_iff hs hb hr _).mpr fun i => ⟨hw i, le_rfl⟩)
    intro i; have he := congrFun (ha.trans hB.symm) i
    change hi S i - diam S / 2 = lo S i + diam S / 2 at he; linarith
  · intro h; refine ⟨center S, (least_radius hs hb).1, ?_⟩
    intro c hc; ext i; obtain ⟨hl, hu⟩ := (encloses_iff hs hb hr c).mp hc i
    dsimp [r] at hl hu; dsimp only [center]; linarith [h i]

private theorem extrema_shift (hs : S.Nonempty) (ht : T.Nonempty) (bs : IsBounded S)
    (bt : IsBounded T) (i : ι) : hi S i ≤ hi T i + hausdorffDist S T ∧
      lo T i - hausdorffDist S T ≤ lo S i := by
  have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded hs ht bs bt
  have one (x : ι → ℝ) (hx : x ∈ S) : x i ≤ hi T i + hausdorffDist S T ∧
      lo T i - hausdorffDist S T ≤ x i := by
    have hε (ε : ℝ) (he : 0 < ε) : x i ≤ hi T i + hausdorffDist S T + ε ∧
        lo T i - hausdorffDist S T ≤ x i + ε := by
      obtain ⟨y, hy, hyx⟩ := exists_dist_lt_of_hausdorffDist_lt hx
        (lt_add_of_pos_right (hausdorffDist S T) he) hfin
      have hd := (dist_le_pi_dist x y i).trans_lt hyx; rw [Real.dist_eq, abs_lt] at hd
      exact ⟨by linarith [(between bt hy i).2], by linarith [(between bt hy i).1]⟩
    exact ⟨le_of_forall_pos_le_add (fun ε he => (hε ε he).1),
      le_of_forall_pos_le_add (fun ε he => (hε ε he).2)⟩
  exact ⟨csSup_le (hs.image _) (by rintro _ ⟨x, hx, rfl⟩; exact (one x hx).1),
    le_csInf (hs.image _) (by rintro _ ⟨x, hx, rfl⟩; exact (one x hx).2)⟩

/-- **Bounding-box midpoint selection is nonexpansive.**
For two nonempty bounded subsets $S,T$ of the same finite real coordinate space, the sup-norm
distance between their bounding-box midpoints is at most the Hausdorff distance between the
sets for that norm.

Source: proved here. -/
theorem center_stable (hs : S.Nonempty) (ht : T.Nonempty) (bs : IsBounded S) (bt : IsBounded T) :
    dist (center S) (center T) ≤ hausdorffDist S T := by
  apply (dist_pi_le_iff hausdorffDist_nonneg).mpr; intro i
  have a := extrema_shift hs ht bs bt i; have b := extrema_shift ht hs bt bs i
  rw [hausdorffDist_comm (s := T) (t := S)] at b
  rw [Real.dist_eq, abs_le]; dsimp only [center]; constructor <;> linarith [a.1, a.2, b.1, b.2]

end SupNormEnclosingCenters
