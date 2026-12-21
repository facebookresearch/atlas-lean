/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Tactic

/-! # Coordinates for circuits in the planar shrinking wedge -/
public noncomputable section
open Topology Set Function Filter Metric
open scoped OnePoint
namespace EarringCircuit
local notation "T" => UnitAddCircle
private def rad (j : ℕ) : ℝ :=
  1 / (j + 1 : ℝ)

private lemma pos (j : ℕ) : 0 < rad j := by unfold rad; positivity

private lemma inj_rad : Injective rad := by intro j k eq; simpa [rad] using eq

private def radii : C(OnePoint ℕ, ℝ) :=
  OnePoint.continuousMapMkNat rad 0 tendsto_one_div_add_atTop_nhds_zero_nat

/-- **The planar shrinking wedge of circles.** The subspace of $\mathbb C$ formed by the circles
with centre and radius $1/(j+1)$ for $j \in \mathbb N$; all of them pass through the origin. -/
abbrev Plane :=
  ↥(⋃ j : ℕ, sphere ((1 / (j + 1 : ℝ) : ℝ) : ℂ) (1 / (j + 1 : ℝ)))

private abbrev turn :=
  AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)

private lemma turn0 : turn 0 = 1 := by simp [turn, AddCircle.homeomorphCircle_apply]

private def plot : C(OnePoint ℕ × T, ℂ) :=
  ⟨fun x ↦ (radii x.1 : ℂ) * (1 - (turn x.2 : ℂ)),
    (Complex.continuous_ofReal.comp (radii.continuous.comp continuous_fst)).mul
      (continuous_const.sub
        (continuous_subtype_val.comp (turn.continuous.comp continuous_snd)))⟩

private lemma plot_at (j : ℕ) (a : T) : plot (j, a) = (rad j : ℂ) * (1 - (turn a : ℂ)) := rfl

private lemma plot_inf (a : T) : plot (∞, a) = 0 := by
  change (0 : ℂ) * _ = 0
  rw [zero_mul]

private lemma plot0 (j : ℕ) : plot (j, 0) = 0 := by rw [plot_at, turn0]; simp

private lemma mem_circle (j : ℕ) (a : T) : plot (j, a) ∈ sphere (rad j : ℂ) (rad j) := by
  rw [mem_sphere, dist_eq_norm, plot_at,
    show (rad j : ℂ) * (1 - (turn a : ℂ)) - rad j = -(rad j : ℂ) * (turn a : ℂ) by ring,
    norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pos _),
    Circle.norm_coe, mul_one]

private lemma meets {j k : ℕ} (ne : j ≠ k) {w : ℂ} (hj : w ∈ sphere (rad j : ℂ) (rad j))
    (hk : w ∈ sphere (rad k : ℂ) (rad k)) : w = 0 := by
  have id (r : ℝ) (h : w ∈ sphere (r : ℂ) r) : w.re ^ 2 + w.im ^ 2 = 2 * r * w.re := by
    rw [mem_sphere, dist_eq_norm] at h; have e := congrArg (fun x : ℝ ↦ x ^ 2) h
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
      Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero] at e
    nlinarith
  have a := id _ hj; have b := id _ hk
  have p : (rad j - rad k) * w.re = 0 := by linarith
  have v : w.re = 0 := (mul_eq_zero.mp p).resolve_left (sub_ne_zero.mpr (inj_rad.ne ne))
  rw [v] at a; norm_num at a; exact Complex.ext v (by simpa using a)

private lemma plot_inj (j : ℕ) : Injective (fun a : T ↦ plot (j, a)) := by
  intro a b h
  change plot (j, a) = plot (j, b) at h; rw [plot_at, plot_at] at h
  apply turn.injective; apply Subtype.ext
  exact
    sub_right_injective
      (mul_left_cancel₀ (show (rad j : ℂ) ≠ 0 by exact_mod_cast (pos j).ne') h)

private lemma plot_surj {w : ℂ} (j : ℕ) (h : w ∈ sphere (rad j : ℂ) (rad j)) :
    ∃ a : T, plot (j, a) = w := by
  let r := rad j; have nr : (r : ℂ) ≠ 0 := by exact_mod_cast (pos j).ne'
  let v : Circle :=
    ⟨((r : ℂ) - w) / r, by
      change dist _ 0 = 1
      rw [dist_zero_right, norm_div, ← dist_eq_norm, dist_comm, mem_sphere.mp h,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pos j), div_self (pos j).ne']⟩
  refine ⟨turn.symm v, ?_⟩; rw [plot_at, turn.apply_symm_apply]
  change (r : ℂ) * (1 - ((r : ℂ) - w) / r) = w; field_simp; ring

private def parametrization : C(OnePoint ℕ × T, Plane) :=
  ⟨fun x ↦
    ⟨plot x, by
      obtain ⟨i, a⟩ := x
      induction i using OnePoint.rec with
      | infty => rw [plot_inf, ← plot0 0]; exact mem_iUnion.mpr ⟨0, mem_circle ..⟩
      | coe j => exact mem_iUnion.mpr ⟨j, mem_circle ..⟩⟩,
    by apply Continuous.subtype_mk; exact plot.continuous⟩

private lemma parQ : IsQuotientMap parametrization := by
  apply IsQuotientMap.of_surjective_continuous _ parametrization.continuous; intro w
  obtain ⟨j, h⟩ := mem_iUnion.mp w.property; obtain ⟨a, e⟩ := plot_surj j h
  exact ⟨(j, a), Subtype.ext e⟩

/-- **The circle of radius $1/(j+1)$.** The map from $\mathbb R/\mathbb Z$ onto that circle of
`Plane` sending the turn $a$ to $r(1-e^{2\pi i a})$, where $r = 1/(j+1)$; turn $0$ is the
origin. -/
def petal (j : ℕ) : C(T, Plane) :=
  parametrization.comp ⟨fun a ↦ (j, a), continuous_const.prodMk continuous_id⟩

/-- **The common point of the circles.** The origin, as the point at turn $0$ of `petal 0`. -/
def hub :=
  petal 0 0

lemma plot_origin : hub.val = 0 := plot0 0

lemma petal_zero (j : ℕ) : petal j 0 = hub :=
  Subtype.ext ((plot0 j).trans (plot0 0).symm)

lemma plane_cases (w : Plane) : ∃ j a, w = petal j a := by
  obtain ⟨j, h⟩ := mem_iUnion.mp w.property; obtain ⟨a, e⟩ := plot_surj j h
  exact ⟨j, a, Subtype.ext e.symm⟩

private def slot (j : ℕ) : C(OnePoint ℕ × T, T) := by
  classical
  let S : Set (OnePoint ℕ) := {↑j}
  have hs : IsClopen S :=
    ⟨isClosed_singleton, by
      simpa [S] using OnePoint.isOpenMap_coe ({ j } : Set ℕ) (isOpen_discrete _)⟩
  refine
    ⟨fun p ↦ if p.1 ∈ S then p.2 else 0,
      continuous_if (fun z hz ↦ ?_) continuous_snd.continuousOn
        continuous_const.continuousOn⟩
  exfalso; change z ∈ frontier (Prod.fst ⁻¹' S : Set (OnePoint ℕ × T)) at hz
  rw [(hs.preimage continuous_fst).frontier_eq] at hz; exact hz

private lemma slot_at (j k : ℕ) (a : T) : slot j (k, a) = if k = j then a else 0 := by
  classical by_cases h : k = j <;> simp [slot, h]

private lemma slot_inf (j : ℕ) (a : T) : slot j (∞, a) = 0 := by classical simp [slot]

private lemma factors (j : ℕ) : FactorsThrough (slot j) parametrization := by
  rintro ⟨i, a⟩ ⟨k, b⟩ h; have e := congrArg Subtype.val h
  change plot (i, a) = plot (k, b) at e
  induction i using OnePoint.rec with
  | infty =>
    induction k using OnePoint.rec with
    | infty => rw [slot_inf, slot_inf]
    | coe k =>
      rw [plot_inf] at e
      have eq : b = 0 := plot_inj k (e.symm.trans (plot0 k).symm)
      rw [slot_inf, eq, slot_at]; simp
  | coe i =>
    induction k using OnePoint.rec with
    | infty =>
      rw [plot_inf] at e
      have eq : a = 0 := plot_inj i (e.trans (plot0 i).symm); rw [slot_inf, eq, slot_at]
      simp
    | coe k =>
      by_cases v : i = k
      · subst k; rw [plot_inj i e]
      · have w := meets v (mem_circle i a) (e ▸ mem_circle k b)
        have ha := plot_inj i (w.trans (plot0 i).symm)
        have hb := plot_inj k (e.symm.trans (w.trans (plot0 k).symm))
        rw [ha, hb, slot_at, slot_at]; simp

/-- **Reading one circle.** The continuous map from `Plane` to $\mathbb R/\mathbb Z$ that sends the
point at turn $a$ of `petal j` to $a$ and every point of the other circles to $0$. -/
def readout (j : ℕ) : C(Plane, T) :=
  parQ.lift (slot j) (factors j)

lemma read_petal (j k : ℕ) (a : T) : readout j (petal k a) = if k = j then a else 0 :=
  (DFunLike.congr_fun (parQ.lift_comp (slot j) (factors j)) ((k : OnePoint ℕ), a)).trans
    (slot_at ..)

lemma read_hub (j : ℕ) : readout j hub = 0 := by rw [← petal_zero j, read_petal]; simp

lemma drawing (j : ℕ) (a : T) :
    (petal j a).val = ((1 / (j + 1 : ℝ) : ℝ) : ℂ) * (1 - (AddCircle.toCircle a : ℂ)) :=
  (plot_at j a).trans (by rw [AddCircle.homeomorphCircle_apply]; rfl)

private lemma shrinking (j : ℕ) (a : T) : dist (petal j a) hub ≤ 2 * rad j := by
  change dist (plot (j, a)) (plot ((0 : ℕ), 0)) ≤ _
  rw [plot0, dist_zero_right, plot_at, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (pos j)]
  have h := norm_sub_le (1 : ℂ) (turn a : ℂ); rw [norm_one, Circle.norm_coe] at h
  nlinarith [mul_nonneg (pos j).le (sub_nonneg.mpr h)]

lemma small_circles {U : Set Plane} (h : U ∈ 𝓝 hub) :
    ∃ N : ℕ, ∀ j ≥ N, ∀ a : T, petal j a ∈ U := by
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.mp h
  have conv : Tendsto (fun j : ℕ ↦ 2 * rad j) atTop (𝓝 0) := by
    simpa [rad] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N, hN⟩ := eventually_atTop.mp (conv.eventually (gt_mem_nhds hε))
  exact ⟨N, fun j hj a ↦ hs (lt_of_le_of_lt (shrinking ..) (hN j hj))⟩

instance connected : PathConnectedSpace Plane := by
  have go (p : Plane) : Joined hub p := by
    obtain ⟨j, a, rfl⟩ := plane_cases p
    exact
      ⟨((PathConnectedSpace.somePath (0 : T) a).map (petal j).continuous).cast
          (petal_zero j).symm rfl⟩
  exact ⟨⟨hub⟩, fun p q ↦ (go p).symm.trans (go q)⟩

private lemma inf_hub (a : T) : parametrization (∞, a) = hub :=
  Subtype.ext ((plot_inf a).trans (plot0 0).symm)

instance locallyConnectedPaths : LocallyPathConnectedSpace Plane := by
  let _ : LocallyPathConnectedSpace T :=
    ((AddCircle.isCoveringMap_coe (1 : ℝ)).isQuotientMap
        QuotientAddGroup.mk_surjective).locallyPathConnectedSpace
  apply locallyPathConnectedSpace_iff_isOpen_pathComponentIn.mpr; intro x U ho
  apply parQ.isOpen_preimage.mp
  apply isOpen_iff_mem_nhds.mpr; rintro ⟨i, a⟩ hx
  induction i using OnePoint.rec with
  | coe n =>
    change JoinedIn U x (petal n a) at hx
    let V : Set T := (petal n) ⁻¹' U; let W := pathComponentIn V a
    have hw : IsOpen W := (ho.preimage (petal n).continuous).pathComponentIn a
    have single : IsOpen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
      simpa using OnePoint.isOpenMap_coe ({ n } : Set ℕ) (isOpen_discrete _)
    apply
      mem_of_superset
        ((single.prod hw).mem_nhds
          (show ((n : OnePoint ℕ), a) ∈ ({(n : OnePoint ℕ)} : Set _) ×ˢ W from
            ⟨rfl, mem_pathComponentIn_self (show a ∈ V from hx.target_mem)⟩))
    rintro ⟨j, b⟩ ⟨hj, hb⟩; change j = (n : OnePoint ℕ) at hj; subst j
    exact
      hx.trans
        (((show JoinedIn V a b from hb).map (petal n).continuous.continuousOn).mono
          (image_preimage_subset (petal n) U))
  | infty =>
    change JoinedIn U x (parametrization (∞, a)) at hx; rw [inf_hub] at hx
    obtain ⟨N, sm⟩ := small_circles (ho.mem_nhds hx.target_mem)
    let F : Set (OnePoint ℕ) := OnePoint.some '' (Finset.range N : Set ℕ)
    have fo : IsOpen Fᶜ :=
      ((Finset.range N).finite_toSet.image OnePoint.some).isClosed.isOpen_compl
    have hin : ∞ ∈ Fᶜ := by rintro ⟨j, _, e⟩; exact OnePoint.coe_ne_infty j e
    apply
      mem_of_superset
        ((fo.prod isOpen_univ).mem_nhds
          (show (∞, a) ∈ Fᶜ ×ˢ (univ : Set T) from ⟨hin, trivial⟩))
    rintro ⟨j, b⟩ ⟨hj, _⟩
    induction j using OnePoint.rec with
    | infty => change JoinedIn U x (parametrization (∞, b)); rw [inf_hub]; exact hx
    | coe
      n =>
      have hn : N ≤ n := by by_contra! e; exact hj ⟨n, Finset.mem_range.mpr e, rfl⟩
      have path := PathConnectedSpace.somePath (0 : T) b; apply hx.trans
      refine
        ⟨(path.map (petal n).continuous).cast (petal_zero n).symm rfl, fun t ↦
          sm n hn (path t)⟩

end EarringCircuit
