/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-! # Recurring receipts from a one-year claims surcharge -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ResetYearPremiumRevenue

/-- **Surcharge and stationary receipts at a filing threshold.** For a discount $d$ and a
cutoff $t$, the first entry is the surcharge $H(t)=t/d+t-t^2/2$, taken as a given price
schedule. The second entry is $H(t)(1-t)/(2-t)$: the charge times the stationary fraction of
expensive years, not the cash collected on the date of the triggering loss.

Read with a loss each year uniform on the unit interval, an insured in the ordinary class who
pays losses below $t$ and reports larger ones, and one expensive year after each report, $H(t)$
is the surcharge at which cutoff $t$ is optimal for the insured; the module does not derive
this indifference characterization.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares alternative
actions. The reporting policy and single-year reset are defined here. -/
def policy (d t : ℝ) : ℝ × ℝ :=
  let h := (1 + 1 / d) * t - t ^ 2 / 2; (h, h * (1 - t) / (2 - t))

/-- **Two different filing surcharges can yield identical recurring receipts.**
For any discount strictly between zero and one, consider the policies indexed by
cutoffs from zero to one, including never and always filing in the ordinary class.
The surcharge rises strictly with that cutoff. Stationary receipts peak at a unique
cutoff strictly between one half and three fifths. Every positive receipt below the
peak comes from exactly two policies, one on each side; their surcharges differ.
The charged-class fraction solves the stationary balance equation at every cutoff.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares individual
payoffs. The surcharge-receipts ambiguity and peak bounds are derived here. -/
theorem revenue (d : ℝ) (disc : d ∈ Set.Ioo 0 1) :
    let I := Set.Icc (0 : ℝ) 1; let H := fun x => (policy d x).1; let R := fun x => (policy d x).2
    StrictMonoOn H I ∧ (∀ t ∈ I,∀ b : ℝ, b=(1 - b) * (1 - t) ↔ b=(1 - t) / (2 - t)) ∧
      ∃ z ∈ Set.Ioo (1 / 2 : ℝ) (3 / 5), (∀ t ∈ I, t≠z → R t<R z) ∧
        ∀ v ∈ Set.Ioo (0 : ℝ) (R z),∃ l ∈ Set.Ioo (0 : ℝ) z,∃ u ∈ Set.Ioo z 1,
          H l<H u ∧ ∀ t ∈ I, R t=v ↔ t=l ∨ t=u := by
  intro I H R; let a := 1 + 1 / d; have dp := disc.1
  have ap : 1<a := by dsimp [a]; linarith only [one_div_pos.mpr dp]
  have charge x : H x=a * x - x ^ 2 / 2 := rfl
  have mono : StrictMonoOn H I := by
    intro x hx y hy lt; rw [charge, charge]
    nlinarith only [mul_pos (sub_pos.mpr lt) (show 0<a - (x + y) / 2 by linarith [hx.2, hy.2])]
  let K := fun x : ℝ => (a - x) * (1 - x) * (2 - x) - H x
  have decreasing : StrictAntiOn K I := by
    intro x hx y hy xy; dsimp [K]
    have p := mul_le_mul (show a - y≤a - x by linarith) (show 1 - y≤1 - x by linarith)
      (sub_nonneg.mpr hy.2) (by linarith [hx.2])
    have q := mul_le_mul p (show 2 - y≤2 - x by linarith) (by linarith [hy.2])
      (mul_nonneg (by linarith [hx.2]) (sub_nonneg.mpr hx.2))
    linarith only [q, mono hx hy xy]
  have cv := intermediate_value_Icc (f := fun x => -K x) (show (1 / 2 : ℝ)≤3 / 5 by norm_num)
    (by dsimp [K, H, policy]; fun_prop)
  have low : 0<K (1 / 2) := by dsimp [K]; rw [charge]; linarith
  have high : K (3 / 5)<0 := by dsimp [K]; rw [charge]; linarith
  obtain ⟨z, hz, kz⟩ := cv (show (0 : ℝ) ∈ Set.Icc (-K (1 / 2)) (-K (3 / 5)) by
    constructor <;> linarith)
  have root : K z=0 := by linarith
  have lo : 1 / 2<z := lt_of_le_of_ne hz.1 (fun e => by rw [e, root] at low; linarith)
  have hi : z<3 / 5 := lt_of_le_of_ne hz.2 (fun e => by rw [← e, root] at high; linarith)
  have zi : z ∈ I := ⟨by linarith, by linarith⟩
  have der x (ix : x ∈ I) : deriv R x=K x / (2 - x) ^ 2 := by
    have h := hasDerivAt_id x
    have f := (h.const_mul a).sub ((h.pow 2).div_const 2)
    have g := (hasDerivAt_const x (1 : ℝ)).sub h
    have v := (f.mul g).div ((hasDerivAt_const x (2 : ℝ)).sub h) (by dsimp; linarith [ix.2])
    rw [show deriv R x=_ from v.deriv]; dsimp [K, H, policy, a]; ring
  have cont : ContinuousOn R I := by
    dsimp [R, policy]; fun_prop (disch := intro x hx; dsimp; linarith [hx.2])
  have left : StrictMonoOn R (Set.Icc 0 z) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (cont.mono (Set.Icc_subset_Icc le_rfl zi.2))
    intro x hx; rw [interior_Icc] at hx; have ix : x ∈ I := ⟨hx.1.le, hx.2.le.trans zi.2⟩
    rw [der _ ix]; exact div_pos (root ▸ decreasing ix zi hx.2) (sq_pos_of_pos (by linarith [ix.2]))
  have right : StrictAntiOn R (Set.Icc z 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) (cont.mono (Set.Icc_subset_Icc zi.1 le_rfl))
    intro x hx; rw [interior_Icc] at hx; have ix : x ∈ I := ⟨zi.1.trans hx.1.le, hx.2.le⟩
    rw [der _ ix]; exact div_neg_of_neg_of_pos (root ▸ decreasing zi ix hx.1)
      (sq_pos_of_pos (by linarith [ix.2]))
  refine ⟨mono, ?_, z,⟨lo, hi⟩, ?_, ?_⟩
  · intro t ht b; rw [eq_div_iff (by linarith [ht.2] : (2 - t)≠0)]
    constructor <;> intro e <;> nlinarith only [e]
  · intro t it ne; rcases lt_or_gt_of_ne ne with lt|gt
    · exact left ⟨it.1, lt.le⟩ ⟨zi.1, le_rfl⟩ lt
    · exact right ⟨le_rfl, zi.2⟩ ⟨gt.le, it.2⟩ gt
  · intro v hv; have r0 : R 0=0 := by norm_num [R, policy]
    have r1 : R 1=0 := by norm_num [R, policy]
    obtain ⟨l, hl, el⟩ := intermediate_value_Icc zi.1 (cont.mono (Set.Icc_subset_Icc le_rfl zi.2))
      (show v ∈ Set.Icc (R 0) (R z) by rw [r0]; exact ⟨hv.1.le, hv.2.le⟩)
    obtain ⟨u, hu, eu⟩ := intermediate_value_Icc' zi.2 (cont.mono (Set.Icc_subset_Icc zi.1 le_rfl))
      (show v ∈ Set.Icc (R 1) (R z) by rw [r1]; exact ⟨hv.1.le, hv.2.le⟩)
    have ll : 0<l := lt_of_le_of_ne hl.1 (fun e => by rw [← e, r0] at el; linarith [hv.1])
    have lr : l<z := lt_of_le_of_ne hl.2 (fun e => by rw [e] at el; linarith [hv.2])
    have ul : z<u := lt_of_le_of_ne hu.1 (fun e => by rw [← e] at eu; linarith [hv.2])
    have ur : u<1 := lt_of_le_of_ne hu.2 (fun e => by rw [e, r1] at eu; linarith [hv.1])
    refine ⟨l,⟨ll, lr⟩, u,⟨ul, ur⟩,
      mono ⟨ll.le, hl.2.trans zi.2⟩ ⟨zi.1.trans hu.1, ur.le⟩ (lr.trans ul), ?_⟩
    intro t it; constructor
    · intro eq; rcases le_total t z with lt|gt
      · exact Or.inl (left.injOn ⟨it.1, lt⟩ hl (eq.trans el.symm))
      · exact Or.inr (right.injOn ⟨gt, it.2⟩ hu (eq.trans eu.symm))
    · rintro (rfl|rfl) <;> assumption

end MathlibExt.GameTheory.ResetYearPremiumRevenue
