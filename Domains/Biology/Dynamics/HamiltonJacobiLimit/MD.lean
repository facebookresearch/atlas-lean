/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.ModelConst
public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Riemann

/-!
# The model data

Draft. The model hypotheses provide bounds, positive lower bounds and Lipschitz constants for the
coefficients, monotone tails and a uniform bound on the Riemann sums of the kernel.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace MD

/-- The model data. -/
structure Data (b d p : Trait → ℝ) (G : ℝ → ℝ) where
  bbar : ℝ
  dbar : ℝ
  pbar : ℝ
  pmin : ℝ
  bmin : ℝ
  gmin : ℝ
  Lp : ℝ
  Lbd : ℝ
  R₀ : ℝ
  W : ℝ
  hb : ∀ x, 0 ≤ b x
  hd : ∀ x, 0 ≤ d x
  hp : ∀ x, 0 ≤ p x
  hG0 : ∀ y, 0 ≤ G y
  hGc : Continuous G
  hbb : ∀ x, b x ≤ bbar
  hdb : ∀ x, d x ≤ dbar
  hpb : ∀ x, p x ≤ pbar
  hpmin : 0 < pmin
  hpm : ∀ x, pmin ≤ p x
  hbmin0 : 0 < bmin
  hbmin : ∀ x, bmin ≤ b x
  hgmin0 : 0 < gmin
  hgmin : ∀ x, gmin ≤ b x - d x
  hLp : 0 ≤ Lp
  hLbd : 0 ≤ Lbd
  hpLip : ∀ x y, |p x - p y| ≤ Lp * dist x y
  hbdLip : ∀ x y, |(b x - d x) - (b y - d y)| ≤ Lbd * dist x y
  hR₀ : 0 ≤ R₀
  hGr : AntitoneOn G (Ici R₀)
  hGl : MonotoneOn G (Iic (-R₀))
  hmom : ∀ a : ℝ, 0 ≤ a → Integrable fun h => G h * Real.exp (a * |h|)
  hW : ∀ h, 0 < h → h ≤ 1 → ∀ s : Finset ℤ, ∑ ℓ ∈ s, h * (G (h * ℓ) * Real.exp (0 * |h * ℓ|)) ≤ W

theorem exists_data {b d p : Trait → ℝ} {G : ℝ → ℝ}
    (hcoeff : (∃ L : ℝ≥0, LipschitzWith L b) ∧
      (∃ L : ℝ≥0, LipschitzWith L d) ∧ (∃ L : ℝ≥0, LipschitzWith L p))
    (hnonneg : ∀ x, 0 ≤ b x ∧ 0 ≤ d x ∧ 0 ≤ p x)
    (hsupercritical : ∀ x, d x < b x ∧ 0 < p x)
    (hG : Continuous G ∧ (∀ h, 0 ≤ G h) ∧ (∫ h : ℝ, G h) = 1)
    (hmoments : ∀ a : ℝ, 0 ≤ a → Integrable (fun h => G h * Real.exp (a * |h|)))
    (htails : ∃ R : ℝ, 0 < R ∧ MonotoneOn G (Set.Iic (-R)) ∧ AntitoneOn G (Set.Ici R)) :
    Nonempty (Data b d p G) := by
  obtain ⟨⟨Lb, hLb⟩, ⟨Ld, hLd⟩, ⟨Lp, hLp⟩⟩ := hcoeff
  obtain ⟨R₀, hR₀, hGl, hGr⟩ := htails
  have hbc := hLb.continuous
  have hdc := hLd.continuous
  have hpc := hLp.continuous
  obtain ⟨bbar, hbb⟩ := ModelConst.exists_le b hbc
  obtain ⟨dbar, hdb⟩ := ModelConst.exists_le d hdc
  obtain ⟨pbar, hpb⟩ := ModelConst.exists_le p hpc
  obtain ⟨pmin, hpmin, hpm⟩ := ModelConst.exists_pos_le p hpc fun x => (hsupercritical x).2
  obtain ⟨bmin, hbmin0, hbmin⟩ := ModelConst.exists_pos_le b hbc fun x =>
    lt_of_le_of_lt (hnonneg x).2.1 (hsupercritical x).1
  obtain ⟨gmin, hgmin0, hgmin⟩ := ModelConst.exists_pos_le (fun x => b x - d x)
    (hbc.sub hdc) fun x => sub_pos.2 (hsupercritical x).1
  obtain ⟨W, hW⟩ := Riemann.exists_sum_le hG.1 hG.2.1 hR₀.le le_rfl hGr hGl
    (by simpa using hmoments 0 le_rfl)
  have hbd : ∀ x y, |(b x - d x) - (b y - d y)| ≤ ((Lb + Ld : ℝ≥0) : ℝ) * dist x y := by
    intro x y
    have h1 := hLb.dist_le_mul x y
    have h2 := hLd.dist_le_mul x y
    rw [Real.dist_eq] at h1 h2
    calc |(b x - d x) - (b y - d y)| = |(b x - b y) - (d x - d y)| := by ring_nf
      _ ≤ |b x - b y| + |d x - d y| := abs_sub _ _
      _ ≤ Lb * dist x y + Ld * dist x y := add_le_add h1 h2
      _ = ((Lb + Ld : ℝ≥0) : ℝ) * dist x y := by push_cast; ring
  exact ⟨{
    bbar := bbar
    dbar := dbar
    pbar := pbar
    pmin := pmin
    bmin := bmin
    gmin := gmin
    Lp := Lp
    Lbd := ((Lb + Ld : ℝ≥0) : ℝ)
    R₀ := R₀
    W := W
    hb := fun x => (hnonneg x).1
    hd := fun x => (hnonneg x).2.1
    hp := fun x => (hnonneg x).2.2
    hG0 := hG.2.1
    hGc := hG.1
    hbb := hbb
    hdb := hdb
    hpb := hpb
    hpmin := hpmin
    hpm := hpm
    hbmin0 := hbmin0
    hbmin := hbmin
    hgmin0 := hgmin0
    hgmin := hgmin
    hLp := Lp.2
    hLbd := NNReal.coe_nonneg _
    hpLip := fun x y => by rw [← Real.dist_eq]; exact hLp.dist_le_mul x y
    hbdLip := hbd
    hR₀ := hR₀.le
    hGr := hGr
    hGl := hGl
    hmom := hmoments
    hW := hW }⟩

end MD

end WantedExt.Biology.HamiltonJacobiLimitWanted
