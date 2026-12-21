/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.DirectLimit
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibExt.Topology.CWComplex.DiskAttachmentChart
public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import Mathlib.Tactic

/-! # The two hemispheres in every dimension of the weak union of spheres -/

public noncomputable section

open Set Metric Topology Function

namespace EquatorialSphere

local notation "E" n => EuclideanSpace ℝ (Fin n)
private abbrev V (n : ℕ) :=
  Fin n → ℝ

private abbrev Coord :=
  ℕ → ℝ

private def cut (n : ℕ) (a : Coord) : Prop :=
  ∀ i, n ≤ i → a i = 0

private def energy (n : ℕ) (a : Coord) : ℝ :=
  ∑ i ∈ Finset.range n, (a i) ^ 2

private lemma energy_step (n : ℕ) (a : Coord) :
    energy (n + 1) a = energy n a + (a n) ^ 2 :=
  Finset.sum_range_succ ..

private lemma stable {n m : ℕ} (h : n ≤ m) {a : Coord} (ha : cut n a) :
    energy m a = energy n a := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [energy_step, ih, ha _ hm]; ring

-- Work with nested copies of the round spheres in the product of their real coordinates.
private abbrev Stage (n : ℕ) :=
  { a : Coord // cut (n + 1) a ∧ energy (n + 1) a = 1 }

private def step (n m : ℕ) (h : n ≤ m) (x : Stage n) : Stage m :=
  ⟨x.val, fun i hi ↦ x.property.1 i (by omega),
    (stable (Nat.succ_le_succ h) x.property.1).trans x.property.2⟩

private instance system : DirectedSystem Stage (fun ⦃i j⦄ (h : i ≤ j) ↦ step i j h) where
  map_self := by intros; rfl
  map_map := by intros; rfl

private lemma stepC (n m : ℕ) (h : n ≤ m) : Continuous (step n m h) :=
  continuous_subtype_val.subtype_mk _

private abbrev L :=
  TopologicalSpace.DirectLimit.Space Stage step stepC

/-- The infinite sphere $S^\infty$: the direct limit of the round unit spheres
$S^n\subset\mathbb R^{n+1}$ under the equatorial inclusions, with the direct-limit (weak)
topology. -/
def limit : TopCat :=
  TopCat.of L

private def inc (n : ℕ) : C(Stage n, limit) :=
  ⟨TopologicalSpace.DirectLimit.of Stage step stepC n,
    TopologicalSpace.DirectLimit.of_continuous Stage step stepC n⟩

private lemma inc_step {n m : ℕ} (h : n ≤ m) (a : Stage n) :
    inc m (step n m h a) = inc n a :=
  TopologicalSpace.DirectLimit.of_comp Stage step stepC h a

private lemma covered (p : limit) : ∃ n, ∃ a : Stage n, inc n a = p := by
  obtain ⟨⟨n, a⟩, rfl⟩ := Quotient.mk_surjective p; exact ⟨n, a, rfl⟩

/-- The continuous map sending a point of `limit` to its sequence of real coordinates. -/
def coordinates : C(limit, ℕ → ℝ) :=
  ⟨TopologicalSpace.DirectLimit.lift Stage step stepC (fun _ ↦ Subtype.val)
      (fun _ _ _ _ ↦ rfl),
    TopologicalSpace.DirectLimit.lift_continuous Stage step stepC _
      (fun _ ↦ continuous_subtype_val) _⟩

private lemma coords_inc (n : ℕ) (a : Stage n) : coordinates (inc n a) = a.val := rfl

lemma coordinates_injective : Injective coordinates := by
  intro p q he
  obtain ⟨n, a, rfl⟩ := covered p; obtain ⟨m, b, rfl⟩ := covered q
  rw [coords_inc, coords_inc] at he; let k := max n m; have hn : n ≤ k := le_max_left ..
  have hm : m ≤ k := le_max_right ..; rw [← inc_step hn a, ← inc_step hm b]
  exact congrArg (inc k) (Subtype.ext he)

instance hausdorff : T2Space limit :=
  T2Space.of_injective_continuous coordinates_injective coordinates.continuous

private lemma closed_limit (A : Set limit) : IsClosed A ↔ ∀ n, IsClosed (inc n ⁻¹' A) := by
  let B : Set L := A
  have h :
    IsClosed B ↔
      IsClosed
        ((@Quotient.mk' _
            (TopologicalSpace.DirectLimit.directLimitSetoid Stage step)) ⁻¹'
          B) :=
    isQuotientMap_quotient_mk'.isClosed_preimage.symm
  exact h.trans isClosed_sigma_iff

private def head (n : ℕ) (a : Coord) : E n :=
  WithLp.toLp 2 (fun i ↦ a i.val)

private def pad {n : ℕ} (x : E n) (i : ℕ) : ℝ :=
  if h : i < n then x ⟨i, h⟩ else 0

private lemma padC (n : ℕ) : Continuous (@pad n) := by
  apply continuous_pi; intro i; by_cases h : i < n
  · simpa only [pad, dite_eq_left h] using
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) ⟨i, h⟩ :
        Continuous (fun x : E n ↦ x ⟨i, h⟩))
  · simpa only [pad, dite_eq_right h] using
      (continuous_const : Continuous (fun _ : E n ↦ (0 : ℝ)))

private lemma headC (n : ℕ) : Continuous (head n) := by
  apply (PiLp.continuous_toLp ..).comp
  exact continuous_pi (fun i ↦ continuous_apply i.val)

private lemma pad_head {a : Coord} (n : ℕ) (h : cut n a) : pad (head n a) = a := by
  funext i; by_cases u : i < n
  · exact dite_eq_left u
  · exact (dite_eq_right u).trans (h i (Nat.le_of_not_gt u)).symm

private lemma head_pad {n : ℕ} (x : E n) : head n (pad x) = x := by
  ext i
  exact dite_eq_left i.isLt

private lemma energy_head (n : ℕ) (a : Coord) : energy n a = ‖head n a‖ ^ 2 := by
  rw [energy, EuclideanSpace.real_norm_sq_eq, ←
    Fin.sum_univ_eq_sum_range (fun i ↦ (a i) ^ 2)]
  rfl

private def stageOf (n : ℕ) (z : sphere (0 : E(n + 1)) 1) : Stage n :=
  ⟨pad z.val, fun i hi ↦ dite_eq_right (Nat.not_lt_of_ge hi), by
    rw [energy_head, head_pad, mem_sphere_zero_iff_norm.mp z.property]; norm_num⟩

private lemma stageOfC (n : ℕ) : Continuous (stageOf n) :=
  ((padC _).comp continuous_subtype_val).subtype_mk _

private lemma stageOnto (n : ℕ) : Surjective (stageOf n) := by
  intro z
  refine ⟨⟨head _ z.val, ?_⟩, Subtype.ext (pad_head _ z.property.1)⟩
  rw [mem_sphere_zero_iff_norm]; have h := (energy_head _ z.val).symm.trans z.property.2
  nlinarith [norm_nonneg (head (n + 1) z.val)]

/-- The inclusion of the round unit sphere $S^n\subset\mathbb R^{n+1}$ into `limit`, padding its
coordinates with zeros. -/
def stage (n : ℕ) : C(sphere (0 : E(n + 1)) 1, limit) :=
  (inc n).comp ⟨stageOf n, stageOfC n⟩

lemma stage_coordinate (n : ℕ) (z : sphere (0 : E(n + 1)) 1) (i : ℕ) :
    coordinates (stage n z) i = if h : i < n + 1 then z.val ⟨i, h⟩ else 0 := by
  unfold stage; exact congrFun (coords_inc n (stageOf n z)) i

lemma stage_embedding (n : ℕ) : IsClosedEmbedding (stage n) := by
  apply Continuous.isClosedEmbedding (stage n).continuous; intro a b e
  apply Subtype.ext; have h := congrArg coordinates e; change pad a.val = pad b.val at h
  simpa only [head_pad] using congrArg (head (n + 1)) h

lemma range_stage (n : ℕ) (p : limit) :
    p ∈ range (stage n) ↔ ∀ i, n < i → coordinates p i = 0 := by
  constructor
  · rintro ⟨z, rfl⟩ i hi; rw [stage_coordinate, dite_eq_right (by omega)]
  · intro h; obtain ⟨m, b, rfl⟩ := covered p
    have hn : cut (n + 1) b.val := fun i hi ↦ h i hi
    have en : energy (n + 1) b.val = 1 := by
      rcases le_total n m with l | l
      · exact (stable (Nat.succ_le_succ l) hn).symm.trans b.property.2
      · exact (stable (Nat.succ_le_succ l) b.property.1).trans b.property.2
    let a : Stage n := ⟨b.val, hn, en⟩; obtain ⟨z, ez⟩ := stageOnto n a
    refine ⟨z, coordinates_injective ?_⟩; change (stageOf n z).val = b.val; rw [ez]

lemma weak_closed (A : Set limit) : IsClosed A ↔ ∀ n, IsClosed (stage n ⁻¹' A) := by
  rw [closed_limit]; apply forall_congr'; intro n
  have q := IsQuotientMap.of_surjective_continuous (stageOnto n) (stageOfC n)
  exact q.isClosed_preimage.symm

private lemma stages_cover (p : limit) : ∃ n, p ∈ range (stage n) := by
  obtain ⟨n, a, rfl⟩ := covered p; exact ⟨n, (range_stage ..).mpr a.property.1⟩

private lemma energy_of_stage {n : ℕ} {p : limit} (hp : p ∈ range (stage n)) :
    energy (n + 1) (coordinates p) = 1 := by
  obtain ⟨z, rfl⟩ := hp
  exact (stageOf n z).property.2

private def sign (b : Bool) : ℝ :=
  if b then 1 else -1

private lemma sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]

/-- The closed hemisphere of $S^n$ inside `limit` on which the last coordinate, of index $n$, is
nonnegative (`b = true`) or nonpositive (`b = false`). -/
def hemisphere (n : ℕ) (b : Bool) : Set limit :=
  range (stage n) ∩ {p | if b then 0 ≤ coordinates p n else coordinates p n ≤ 0}

/-- The open hemisphere of $S^n$ inside `limit` on which the last coordinate, of index $n$, is
positive (`b = true`) or negative (`b = false`). -/
def interiorCell (n : ℕ) (b : Bool) : Set limit :=
  range (stage n) ∩ {p | if b then 0 < coordinates p n else coordinates p n < 0}

private lemma hemi_union (n : ℕ) :
    hemisphere n true ∪ hemisphere n false = range (stage n) := by
  ext p
  change (_ ∧ 0 ≤ coordinates p n) ∨ (_ ∧ coordinates p n ≤ 0) ↔ _; constructor
  · rintro (h | h) <;> exact h.1
  · intro h
    exact (le_total 0 (coordinates p n)).elim (fun s ↦ .inl ⟨h, s⟩) (fun s ↦ .inr ⟨h, s⟩)

-- Over the closed Euclidean ball, the final coordinate has a chosen square-root sign.
private def signedSeq {n : ℕ} (b : Bool) (v : E n) (i : ℕ) : ℝ :=
  if h : i < n then v ⟨i, h⟩ else if i = n then sign b * Real.sqrt (1 - ‖v‖ ^ 2) else 0

private lemma sequenceC (n : ℕ) (b : Bool) : Continuous (@signedSeq n b) := by
  apply continuous_pi; intro i; by_cases h : i < n
  · simpa only [signedSeq, dite_eq_left h] using
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) ⟨i, h⟩)
  · by_cases e : i = n <;>
        simp only [signedSeq, dite_eq_right h, e, ite_true, ite_false, Nat.lt_irrefl,
          dite_false] <;>
      fun_prop

private lemma seq_head {n : ℕ} (b : Bool) (v : E n) : head n (signedSeq b v) = v := by
  ext i; exact dite_eq_left i.isLt

private lemma seq_last {n : ℕ} (b : Bool) (v : E n) :
    signedSeq b v n = sign b * Real.sqrt (1 - ‖v‖ ^ 2) := by simp [signedSeq]

private def liftBall (n : ℕ) (b : Bool) (v : closedBall (0 : E n) 1) : Stage n := by
  have hv := mem_closedBall_zero_iff.mp v.property; have hn := norm_nonneg v.val
  have hs : 0 ≤ 1 - ‖v.val‖ ^ 2 := by nlinarith
  refine ⟨signedSeq b v.val, ?_, ?_⟩
  · intro i hi; simp [signedSeq, show ¬i < n by omega, show i ≠ n by omega]
  · rw [energy_step, energy_head, seq_head, seq_last, mul_pow, sign_sq, Real.sq_sqrt hs]
    ring

private lemma liftBallC (n : ℕ) (b : Bool) : Continuous (liftBall n b) :=
  ((sequenceC n b).comp continuous_subtype_val).subtype_mk _

private def liftPoint (n : ℕ) (b : Bool) (v : closedBall (0 : E n) 1) : limit :=
  inc n (liftBall n b v)

private lemma lift_coords (n : ℕ) (b : Bool) (v : closedBall (0 : E n) 1) :
    coordinates (liftPoint n b v) = signedSeq b v.val := rfl

private lemma lift_mem (n : ℕ) (b : Bool) (v : closedBall (0 : E n) 1) :
    liftPoint n b v ∈ hemisphere n b := by
  refine ⟨(range_stage ..).mpr (liftBall n b v).property.1, ?_⟩
  change (if b then 0 ≤ coordinates _ n else coordinates _ n ≤ 0)
  rw [lift_coords, seq_last]; cases b <;> simp [sign, Real.sqrt_nonneg]

private lemma lift_strict (n : ℕ) (b : Bool) (v : closedBall (0 : E n) 1) :
    liftPoint n b v ∈ interiorCell n b ↔ ‖v.val‖ < 1 := by
  have st : liftPoint n b v ∈ range (stage n) := (lift_mem n b v).1; unfold interiorCell
  rw [mem_inter_iff, and_iff_right st]
  change (if b then 0 < coordinates _ n else coordinates _ n < 0) ↔ _
  rw [lift_coords, seq_last]
  have eq : 0 < Real.sqrt (1 - ‖v.val‖ ^ 2) ↔ ‖v.val‖ < 1 := by
    rw [Real.sqrt_pos]
    have h := norm_nonneg v.val; constructor <;> intro l <;> nlinarith
  cases b <;> simp [sign, eq]

private lemma lift_onto_hemisphere (n : ℕ) (b : Bool) {p : limit} (hp : p ∈ hemisphere n b) :
    ∃ v : closedBall (0 : E n) 1, liftPoint n b v = p := by
  have h := energy_of_stage hp.1; rw [energy_step, energy_head] at h
  let w := head n (coordinates p); have he : ‖w‖ ^ 2 + (coordinates p n) ^ 2 = 1 := h
  have normle : ‖w‖ ≤ 1 := by nlinarith [sq_nonneg (coordinates p n), norm_nonneg w]
  let v : closedBall (0 : E n) 1 := ⟨w, mem_closedBall_zero_iff.mpr normle⟩
  refine ⟨v, coordinates_injective ?_⟩; rw [lift_coords]; funext i; unfold signedSeq
  split_ifs with hi eq
  · rfl
  · subst i; have ex : 1 - ‖v.val‖ ^ 2 = (coordinates p n) ^ 2 := by linarith
    rw [ex, Real.sqrt_sq_eq_abs]; have eb := hp.2; cases b
    · change coordinates p n ≤ 0 at eb; simp [sign, abs_of_nonpos eb]
    · change 0 ≤ coordinates p n at eb; simp [sign, abs_of_nonneg eb]
  · exact ((range_stage n p).mp hp.1 i (by omega)).symm

-- Transport the max-norm CW ball to the round disk; use the same map on its boundary.
private lemma round (d : ℕ) :
    ∃ H : V d ≃ₜ E d, H '' ball 0 1 = ball 0 1 ∧ H '' closedBall 0 1 = closedBall 0 1 := by
  obtain ⟨H, ho, hc, _⟩ := TopCat.CellAttachmentChart.exists_round_chart d
  exact ⟨H, ho, hc⟩

private def diskChart (n : ℕ) : V n ≃ₜ E n :=
  (round n).choose

private lemma chart_open (n : ℕ) (u : V n) : u ∈ ball 0 1 ↔ ‖diskChart n u‖ < 1 := by
  rw [← mem_ball_zero_iff, ← (round n).choose_spec.1]
  exact (diskChart n).injective.mem_set_image.symm

private lemma chart_closed (n : ℕ) (u : V n) :
    u ∈ closedBall 0 1 ↔ ‖diskChart n u‖ ≤ 1 := by
  rw [← mem_closedBall_zero_iff, ← (round n).choose_spec.2]
  exact (diskChart n).injective.mem_set_image.symm

private def draw (n : ℕ) (b : Bool) (u : V n) : limit := by
  classical
  exact if h : u ∈ closedBall 0 1 then
    liftPoint n b ⟨diskChart n u, mem_closedBall_zero_iff.mpr ((chart_closed n u).mp h)⟩
  else inc 0 (stageOf 0 ⟨EuclideanSpace.single 0 1, by simp⟩)

private lemma draw_eq (n : ℕ) (b : Bool) {u : V n} (h : u ∈ closedBall 0 1) :
    draw n b u =
      liftPoint n b
        ⟨diskChart n u, mem_closedBall_zero_iff.mpr ((chart_closed n u).mp h)⟩ := by
  classical
  exact dite_eq_left h

private lemma draw_cont (n : ℕ) (b : Bool) : ContinuousOn (draw n b) (closedBall 0 1) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  let F (u : closedBall (0 : V n) 1) : closedBall (0 : E n) 1 :=
    ⟨diskChart n u.val, mem_closedBall_zero_iff.mpr ((chart_closed n _).mp u.property)⟩
  have cc : Continuous (fun u : closedBall (0 : V n) 1 ↦ liftPoint n b (F u)) :=
    (inc n).continuous.comp
      ((liftBallC n b).comp
        (((diskChart n).continuous.comp continuous_subtype_val).subtype_mk _))
  exact cc.congr (fun u ↦ (draw_eq n b u.property).symm)

private def inverse (n : ℕ) (p : limit) : V n :=
  (diskChart n).symm (head n (coordinates p))

private lemma left_inverse (n : ℕ) (b : Bool) {u : V n} (hu : u ∈ closedBall 0 1) :
    inverse n (draw n b u) = u := by
  rw [draw_eq n b hu]; unfold inverse
  rw [lift_coords, seq_head]; exact (diskChart n).symm_apply_apply u

private lemma picture (n : ℕ) (b : Bool) : draw n b '' closedBall 0 1 = hemisphere n b := by
  ext p; constructor
  · rintro ⟨u, hu, rfl⟩; rw [draw_eq n b hu]; exact lift_mem ..
  · intro hp; obtain ⟨v, e⟩ := lift_onto_hemisphere n b hp; let u := (diskChart n).symm v.val
    have ev : diskChart n u = v.val := (diskChart n).apply_symm_apply _
    have hu : u ∈ closedBall 0 1 :=
      (chart_closed n u).mpr (ev ▸ mem_closedBall_zero_iff.mp v.property)
    refine ⟨u, hu, ?_⟩; rw [draw_eq n b hu]
    exact (congrArg (liftPoint n b) (Subtype.ext ev)).trans e

private lemma open_picture (n : ℕ) (b : Bool) :
    draw n b '' ball 0 1 = interiorCell n b := by
  have test {u : V n} (hu : u ∈ closedBall 0 1) :
    draw n b u ∈ interiorCell n b ↔ u ∈ ball 0 1 := by
    rw [draw_eq n b hu, lift_strict]
    exact (chart_open n u).symm
  ext p; constructor
  · rintro ⟨u, hu, rfl⟩; exact (test (ball_subset_closedBall hu)).mpr hu
  · rintro ⟨hp, sg⟩
    have hin : p ∈ hemisphere n b := by
      refine ⟨hp, ?_⟩; cases b
      · exact le_of_lt (show coordinates p n < 0 from sg)
      · exact le_of_lt (show 0 < coordinates p n from sg)
    obtain ⟨u, hu, rfl⟩ := (picture n b).symm ▸ hin
    exact ⟨u, (test hu).mp ⟨hp, sg⟩, rfl⟩

private lemma open_nz {n : ℕ} {b : Bool} {z : limit} (h : z ∈ interiorCell n b) :
    coordinates z n ≠ 0 := by
  cases b
  · exact (show coordinates z n < 0 from h.2).ne
  · exact (show 0 < coordinates z n from h.2).ne'

private lemma stages_mono {n m : ℕ} (h : n ≤ m) : range (stage n) ⊆ range (stage m) := by
  intro p hp; apply (range_stage ..).mpr; intro i hi
  exact (range_stage ..).mp hp i (lt_of_le_of_lt h hi)

lemma lower_hemisphere {m n : ℕ} (h : m < n) (b : Bool) :
    range (stage m) ⊆ hemisphere n b := by
  intro p hp; refine ⟨stages_mono h.le hp, ?_⟩
  have e : coordinates p n = 0 := (range_stage m p).mp hp n h
  cases b <;> change _ ≤ _ <;> simp [e]

lemma hemispheres_cover (n : ℕ) :
    hemisphere n true ∪ hemisphere n false = range (stage n) :=
  hemi_union n

private lemma same_cell {n m : ℕ} {b c : Bool} {z : limit} (hn : z ∈ interiorCell n b)
    (hm : z ∈ interiorCell m c) : n = m ∧ b = c := by
  have eq : n = m := by
    rcases lt_trichotomy n m with l | l | l
    · exact ((open_nz hm) ((range_stage ..).mp hn.1 m l)).elim
    · exact l
    · exact ((open_nz hn) ((range_stage ..).mp hm.1 n l)).elim
  subst m; refine ⟨rfl, ?_⟩
  cases b <;> cases c <;>
    first
    | rfl
    |
      exact
        (lt_asymm (show coordinates z n < 0 from hn.2)
            (show 0 < coordinates z n from hm.2)).elim
    |
      exact
        (lt_asymm (show 0 < coordinates z n from hn.2)
            (show coordinates z n < 0 from hm.2)).elim

private lemma cut_back {n : ℕ} {z : limit} (hz : z ∈ range (stage (n + 1)))
    (h : coordinates z (n + 1) = 0) : z ∈ range (stage n) := by
  apply (range_stage ..).mpr; intro i hi
  rcases eq_or_lt_of_le (show n + 1 ≤ i from hi) with e | e
  · exact e ▸ h
  · exact (range_stage ..).mp hz i e

private def cellChart (n : ℕ) (b : Bool) : PartialEquiv (V n) limit :=
  InjOn.toPartialEquiv (draw n b) (ball 0 1)
    (fun _ hv _ hw e ↦
      (left_inverse n b (ball_subset_closedBall hv)).symm.trans
        ((congrArg (inverse n) e).trans (left_inverse n b (ball_subset_closedBall hw))))

private lemma invC (n : ℕ) (b : Bool) :
    ContinuousOn (cellChart n b).symm (cellChart n b).target := by
  have c : Continuous (inverse n) :=
    (diskChart n).symm.continuous.comp ((headC n).comp coordinates.continuous)
  apply c.continuousOn.congr; rintro _ ⟨u, hu, rfl⟩
  exact
    ((cellChart n b).left_inv hu).trans
      (left_inverse n b (ball_subset_closedBall hu)).symm

private lemma disjoint_cells :
    (univ : Set (Σ _ : ℕ, Bool)).PairwiseDisjoint
      (fun a ↦ cellChart a.1 a.2 '' ball 0 1) := by
  intro ⟨n, b⟩ _ ⟨m, c⟩ _ ne; apply disjoint_left.mpr; intro z h k
  change z ∈ draw n b '' ball 0 1 at h; change z ∈ draw m c '' ball 0 1 at k
  rw [open_picture] at h k; obtain ⟨rfl, rfl⟩ := same_cell h k; exact ne rfl

private lemma boundary_lower (n : ℕ) (b : Bool) :
    MapsTo (cellChart n b) (sphere 0 1)
      (⋃ (m < n) (c : Bool), cellChart m c '' closedBall 0 1) := by
  intro u hu; have cl := sphere_subset_closedBall hu; let z := draw n b u
  have inH : z ∈ hemisphere n b := (picture n b) ▸ mem_image_of_mem _ cl
  have zero : coordinates z n = 0 := by
    change coordinates (draw n b u) n = 0
    rw [draw_eq n b cl, lift_coords, seq_last]
    have hle : ‖diskChart n u‖ ≤ 1 := (chart_closed n u).mp cl
    have hnot : ¬‖diskChart n u‖ < 1 := fun e ↦
      (mem_ball.mp ((chart_open n u).mpr e)).ne (mem_sphere.mp hu)
    rw [le_antisymm hle (le_of_not_gt hnot)]; norm_num
  cases n with
  | zero =>
    have he := energy_of_stage inH.1; change energy 1 (coordinates z) = 1 at he
    simp [energy, zero] at he
  | succ m =>
    have incl := cut_back inH.1 zero; rw [← hemi_union] at incl; apply mem_iUnion.mpr
    refine ⟨m, mem_iUnion.mpr ⟨Nat.lt_succ_self _, ?_⟩⟩; rcases incl with h | h
    · exact mem_iUnion.mpr ⟨true, (picture m true).symm ▸ h⟩
    · exact mem_iUnion.mpr ⟨false, (picture m false).symm ▸ h⟩

-- On each finite stage just two closed characteristic images are needed.
private lemma weak_cells (A : Set limit)
    (h : ∀ n b, IsClosed (A ∩ cellChart n b '' closedBall 0 1)) : IsClosed A := by
  apply (weak_closed A).mpr; intro n
  have eq :
    stage n ⁻¹' A = stage n ⁻¹' ((A ∩ hemisphere n true) ∪ (A ∩ hemisphere n false)) := by
    rw [← inter_union_distrib_left, hemi_union, preimage_inter, preimage_range,
      inter_univ]
  exact
    eq ▸
      (((picture n true) ▸ h n true).union ((picture n false) ▸ h n false)).preimage
        (stage n).continuous

private lemma exhaust : (⋃ n, ⋃ b : Bool, cellChart n b '' closedBall 0 1) = univ := by
  apply eq_univ_of_forall; intro z; obtain ⟨n, hn⟩ := stages_cover z
  rw [← hemi_union] at hn; apply mem_iUnion.mpr; refine ⟨n, ?_⟩; rcases hn with h | h
  · exact mem_iUnion.mpr ⟨true, (picture ..).symm ▸ h⟩
  · exact mem_iUnion.mpr ⟨false, (picture ..).symm ▸ h⟩

/-- The hemispherical CW structure on `limit`: two cells in each dimension $n$, whose open cells
are the open hemispheres `interiorCell n b` and whose closed cells are the closed hemispheres
`hemisphere n b`. -/
@[implicit_reducible]
def decomposition : CWComplex (univ : Set limit) :=
  CWComplex.mkFiniteType univ (fun _ ↦ Bool) cellChart (fun _ ↦ inferInstance)
    (fun _ _ ↦ rfl) draw_cont invC disjoint_cells boundary_lower
    (fun A _ h ↦ weak_cells A h) exhaust

attribute [local instance] decomposition
/-- The labelling of the two $n$-cells of `decomposition` by `Bool`, matching `interiorCell n b`
and `hemisphere n b`. -/
def index (n : ℕ) : Bool ≃ Topology.CWComplex.cell (univ : Set limit) n :=
  Equiv.refl _

lemma open_cell (n : ℕ) (b : Bool) :
    Topology.CWComplex.openCell (C := univ) n (index n b) = interiorCell n b :=
  open_picture n b

lemma closed_cell (n : ℕ) (b : Bool) :
    Topology.CWComplex.closedCell (C := univ) n (index n b) = hemisphere n b :=
  picture n b

lemma closed_cells_cover (n : ℕ) :
    Topology.CWComplex.closedCell (C := univ) n (index n true) ∪
        Topology.CWComplex.closedCell (C := univ) n (index n false) =
      range (stage n) :=
  by rw [closed_cell, closed_cell, hemi_union]

lemma skeleton_stage (n : ℕ) :
    (Topology.CWComplex.skeleton (univ : Set limit) n : Set limit) = range (stage n) := by
  ext z; change z ∈ Topology.CWComplex.skeleton (univ : Set limit) n ↔ _; constructor
  · intro h; obtain ⟨m, hm, c, hc⟩ := Topology.CWComplex.mem_skeleton_iff.mp h
    obtain ⟨b, rfl⟩ := (index m).surjective c; rw [open_cell] at hc
    exact stages_mono (by exact_mod_cast hm) hc.1
  · intro h; rw [← closed_cells_cover] at h
    rcases h with h | h <;> exact Topology.CWComplex.closedCell_subset_skeleton _ _ h

lemma open_cell_member (n : ℕ) (b : Bool) (p : limit) :
    p ∈ Topology.CWComplex.openCell (C := univ) n (index n b) ↔
      p ∈ range (stage n) ∧ (if b then 0 < coordinates p n else coordinates p n < 0) :=
  by rw [open_cell]; rfl

lemma closed_cell_member (n : ℕ) (b : Bool) (p : limit) :
    p ∈ Topology.CWComplex.closedCell (C := univ) n (index n b) ↔
      p ∈ range (stage n) ∧ (if b then 0 ≤ coordinates p n else coordinates p n ≤ 0) :=
  by rw [closed_cell]; rfl

lemma hemisphere_iff (n : ℕ) (b : Bool) (p : limit) :
    p ∈ hemisphere n b ↔
      p ∈ range (stage n) ∧ (if b then 0 ≤ coordinates p n else coordinates p n ≤ 0) :=
  Iff.rfl

/-- **The equator shared by the two closed hemispheres of a coordinate sphere.**

In the weak union of the coordinate spheres, the closed positive and negative hemispheres in
stage $S^{n+1}$ intersect in exactly the embedded stage $S^n$, for every $n\geq0$.

Source: Follows A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
Cambridge University Press, 2002; author's online edition, PDF dated 26 October 2022, Chapter 0,
“Cell Complexes,” printed p. 7. -/
lemma equator (n : ℕ) :
    hemisphere (n + 1) true ∩ hemisphere (n + 1) false = range (stage n) := by
  ext p; constructor
  · rintro ⟨a, b⟩; apply cut_back a.1; exact le_antisymm b.2 a.2
  · intro h
    exact
      ⟨lower_hemisphere (Nat.lt_succ_self n) true h,
        lower_hemisphere (Nat.lt_succ_self n) false h⟩

lemma finite_type : CWComplex.FiniteType (univ : Set limit) :=
  CWComplex.finiteType_mkFiniteType univ (fun _ ↦ Bool) cellChart (fun _ ↦ inferInstance)
    (fun _ _ ↦ rfl) draw_cont invC disjoint_cells boundary_lower
    (fun A _ h ↦ weak_cells A h) exhaust

/-- **Two hemispherical cells in each dimension of the infinite sphere.**

Give $S^\infty$ the weak topology of its increasing union of finite coordinate spheres. In the
hemispherical CW structure there are exactly two $n$-cells for each $n\geq0$. The $n$-skeleton
is the embedded coordinate sphere $S^n$. The closed cells labeled positive and negative are
the subsets of $S^n$ where the final coordinate is nonnegative and nonpositive, respectively.

Source: Follows A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
Cambridge University Press, 2002; author's online edition, PDF dated 26 October 2022, Chapter 0,
“Cell Complexes,” printed p. 7. -/
lemma skeletal_cells (n : ℕ) :
    Nat.card (Topology.CWComplex.cell (univ : Set limit) n) = 2 ∧
      (Topology.CWComplex.skeleton (univ : Set limit) n : Set limit) = range (stage n) ∧
      ∀ b : Bool, Topology.CWComplex.closedCell (C := univ) n (index n b) = hemisphere n b := by
  refine ⟨?_, skeleton_stage n, closed_cell n⟩
  rw [Nat.card_congr (index n).symm, Nat.card_eq_fintype_card]; decide

end EquatorialSphere
