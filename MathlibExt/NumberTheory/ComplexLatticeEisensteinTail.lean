/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Counting a shell and bounding the Eisenstein tail

Around each lattice point put a disk small enough for all the disks to be disjoint.
Subtract the inner disk to control a unit shell. For the tail, apply the disk count on
successive dyadic shells and sum a geometric series.
-/

namespace MetaMathlibExt
open MeasureTheory Metric Set Finset
open scoped ENNReal
noncomputable section

private lemma diskArea (x : ℂ) {r : ℝ} (hr : 0 ≤ r) : volume.real (ball x r) = r ^ 2 * Real.pi := by
  simp [measureReal_def,Complex.volume_ball,hr]

private lemma packed (L : PeriodPair) : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
    ∀ (s : Finset L.lattice) {lo hi : ℝ}, 0 ≤ lo → lo ≤ hi →
    (∀ x ∈ s, lo + r ≤ ‖(x : ℂ)‖ ∧ ‖(x : ℂ)‖ < hi - r) →
      (s.card : ℝ) * r ^ 2 ≤ hi ^ 2 - lo ^ 2 := by
  classical
  obtain ⟨δ,δ0,sep⟩ := Metric.isOpen_iff.mp (isOpen_discrete ({0} : Set L.lattice)) 0 rfl
  let r := min (δ/2) (1:ℝ)
  have r0 : 0<r := lt_min (by linarith) zero_lt_one
  have dis (x y : L.lattice) (ne : x≠y) : Disjoint (ball (x:ℂ) r) (ball (y:ℂ) r) := by
    rw [Set.disjoint_left]; intro z hx hy
    have dist : dist (x:ℂ) y < δ := by
      have le := dist_triangle (x:ℂ) z (y:ℂ); rw [dist_comm (x:ℂ) z] at le
      linarith [mem_ball.mp hx,mem_ball.mp hy,min_le_left (δ/2) (1:ℝ)]
    apply ne; exact sub_eq_zero.mp (sep
      (show x-y ∈ ball (0:L.lattice) δ by simpa [mem_ball,dist_eq_norm] using dist))
  refine ⟨r,r0,min_le_right ..,?_⟩
  intro s lo hi l0 lh h
  let U := ⋃ x∈s, ball (x:ℂ) r
  have vol : volume.real U=s.card*(r^2*Real.pi) := by
    rw [show volume.real U=∑ x∈s,volume.real (ball (x:ℂ) r) from
      measureReal_biUnion_finset (fun x _ y _ ne ↦ dis x y ne) (fun _ _ ↦ measurableSet_ball)]
    simp [diskArea _ r0.le]
  have sub : U ⊆ ball 0 hi \ ball (0:ℂ) lo := by
    intro z hz; obtain ⟨x,hx,hz⟩ := Set.mem_iUnion₂.mp hz
    have H := h x hx; have hdist := mem_ball.mp hz
    have up := dist_triangle z (x:ℂ) 0; have low := dist_triangle (x:ℂ) z 0
    simp only [dist_zero_right] at up low; rw [dist_comm (x:ℂ) z] at low
    simp only [Set.mem_sdiff,mem_ball_zero_iff,not_lt]; constructor <;> linarith [H.1,H.2]
  have bound := measureReal_mono (μ:=volume) sub
    (measure_ne_top_of_subset (Set.sdiff_subset ..) (measure_ball_lt_top ..).ne)
  rw [vol,measureReal_sdiff (ball_subset_ball lh) measurableSet_ball (measure_ball_lt_top ..).ne,
    diskArea _ (l0.trans lh), diskArea _ l0] at bound
  have hπ : ((s.card:ℝ)*r^2)*Real.pi≤(hi^2-lo^2)*Real.pi := by linarith [bound]
  exact le_of_mul_le_mul_right hπ Real.pi_pos

/-- **Unit-shell counts of a complex lattice grow at most linearly and bound its Eisenstein
tails.** For a lattice $L\subset\mathbb C$ there is $C>0$ with
$\#\{\omega\in L: n\le|\omega|<n+1\}\le C(n+1)$ for every integer $n\ge1$. For each integer
$k>2$ there is $C_k>0$ with $\sum_{\omega\in L,\,|\omega|\ge R}|\omega|^{-k}\le C_kR^{2-k}$ for
every real $R\ge1$.

Source: Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2019, Lecture 15,
Lemma 15.22 and its annulus argument, pp. 8–9,
<https://math.mit.edu/classes/18.783/2019/LectureNotes15.pdf#page=8>.
The radial tail rate and the constants from disk packing are derived here. -/
public theorem complex_lattice_unit_shell_and_eisenstein_tail_bound (L : PeriodPair) :
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (Set.ncard {ω : L.lattice | (n : ℝ) ≤ ‖(ω : ℂ)‖ ∧ ‖(ω : ℂ)‖ < n + 1} : ℝ) ≤ C * (n + 1)) ∧
    ∀ k : ℕ, 2 < k → ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      (∑' ω : L.lattice, if R ≤ ‖(ω : ℂ)‖ then (‖(ω : ℂ)‖ ^ k)⁻¹ else 0) ≤ C * (R ^ 2 / R ^ k) := by
  classical
  obtain ⟨r,r0,r1,pack⟩ := packed L
  constructor
  · refine ⟨9/r^2,by positivity,?_⟩; intro n hn
    let S := {ω : L.lattice | (n:ℝ)≤‖(ω:ℂ)‖ ∧ ‖(ω:ℂ)‖ < n+1}
    have finite : S.Finite := by
      have f := (isCompact_closedBall (0:L.lattice) (n+1:ℝ)).finite_of_discrete
      exact f.subset fun x hx ↦ mem_closedBall_zero_iff.mpr hx.2.le
    have n1 : (1:ℝ)≤n := by exact_mod_cast hn
    have h := pack finite.toFinset (lo:=(n:ℝ)-r) (hi:=n+1+r) (by linarith) (by linarith)
      (fun x hx ↦ by obtain ⟨l,u⟩ := finite.mem_toFinset.mp hx; exact ⟨by linarith,by linarith⟩)
    change (S.ncard:ℝ) ≤ _; rw [Set.ncard_eq_toFinset_card S finite]
    rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos r0)]
    nlinarith [mul_nonneg (sub_nonneg.mpr r1) (show (0:ℝ)≤4*n+2 by positivity)]
  · intro k hk
    let q : ℝ := 4/2^k
    have q0 : 0<q := by dsimp [q]; positivity
    have q1 : q<1 := by
      dsimp [q]; rw [div_lt_one₀ (by positivity)]
      exact_mod_cast (show (2:ℕ)^2<2^k from Nat.pow_lt_pow_right (by decide) hk)
    let C := 9 / r^2 * (1-q)⁻¹
    refine ⟨C,by dsimp [C]; positivity,?_⟩
    intro R hR
    have R0 : 0<R := lt_of_lt_of_le zero_lt_one hR
    let layer (j : ℕ) := R*(2:ℝ)^j
    let shell (x : L.lattice) :=
      (exists_nat_pow_near (x:=max 1 (‖(x:ℂ)‖/R)) (le_max_left ..) (by norm_num : (1:ℝ)<2)).choose
    have loc (x : L.lattice) (hx : R≤‖(x:ℂ)‖) :
        layer (shell x)≤‖(x:ℂ)‖ ∧ ‖(x:ℂ)‖ < 2*layer (shell x) := by
      have H := (exists_nat_pow_near (x:=max 1 (‖(x:ℂ)‖/R)) (le_max_left ..)
        (by norm_num : (1:ℝ)<2)).choose_spec
      change 2^(shell x) ≤ max 1 (‖(x:ℂ)‖/R) ∧ max 1 (‖(x:ℂ)‖/R)<2^(shell x+1) at H
      rw [max_eq_right ((le_div_iff₀ R0).mpr (by simpa using hx))] at H
      rw [pow_succ] at H; dsimp [layer]
      constructor <;> nlinarith [(le_div_iff₀ R0).mp H.1,(div_lt_iff₀ R0).mp H.2]
    apply Real.tsum_le_of_sum_le (fun x ↦ by split_ifs <;> positivity)
    intro s
    let t : Finset L.lattice := s.filter (fun x : L.lattice ↦ R≤‖(x:ℂ)‖)
    have bound (j : ℕ) : (∑ x ∈ t.filter (fun x ↦ shell x=j), (‖(x:ℂ)‖^k)⁻¹) ≤
        9/r^2*(R^2/R^k)*q^j := by
      let w := t.filter (fun x ↦ shell x=j)
      have low : 1≤layer j := by
        dsimp [layer]; exact one_le_mul_of_one_le_of_one_le hR (one_le_pow₀ (by norm_num))
      have cone (x) (hx : x∈w) : layer j ≤ ‖(x:ℂ)‖ ∧ ‖(x:ℂ)‖ < 2*layer j := by
        obtain ⟨xt,eq⟩ := Finset.mem_filter.mp hx
        simpa only [eq] using loc x (Finset.mem_filter.mp xt).2
      have area := pack w (lo:=0) (hi:=2*layer j+r) (by norm_num) (by linarith)
        (fun x hx ↦ ⟨by linarith [(cone x hx).1],by linarith [(cone x hx).2]⟩)
      have count : (w.card:ℝ)*r^2 ≤ 9*(layer j)^2 := by
        have h := pow_le_pow_left₀ (by linarith : 0≤2*layer j+r)
          (show 2*layer j+r≤3*layer j by linarith) 2
        nlinarith
      have L0 : 0 < layer j := lt_of_lt_of_le zero_lt_one low
      calc _ ≤ ∑ _x ∈ w, ((layer j)^k)⁻¹ := Finset.sum_le_sum (fun x hx ↦
        inv_anti₀ (pow_pos L0 _) (pow_le_pow_left₀ L0.le (cone x hx).1 k))
           _ = (w.card:ℝ)*((layer j)^k)⁻¹ := by simp
           _ ≤ (9/r^2)*(layer j)^2/((layer j)^k) := by
             apply (le_div_iff₀ (pow_pos L0 _)).mpr; field_simp; nlinarith [count]
           _ = _ := by
             dsimp [layer,q]; rw [mul_pow,mul_pow,div_pow]
             rw [show (4:ℝ)=(2:ℝ)^2 by norm_num]; simp only [←pow_mul]; ring_nf
    change (∑ x ∈ s, if R≤‖(x:ℂ)‖ then (‖(x:ℂ)‖^k)⁻¹ else 0) ≤ _
    calc _ = ∑ x ∈ t, (‖(x:ℂ)‖^k)⁻¹ := by rw [Finset.sum_filter]
         _ = ∑ j ∈ t.image shell, ∑ x ∈ t.filter (fun x ↦ shell x=j), (‖(x:ℂ)‖^k)⁻¹ :=
           (Finset.sum_fiberwise_of_maps_to (fun x hx ↦ Finset.mem_image_of_mem _ hx) _).symm
         _ ≤ ∑ j ∈ t.image shell, (9/r^2*(R^2/R^k))*q^j := Finset.sum_le_sum fun j _ ↦ bound j
         _ ≤ _ := by
           rw [←Finset.mul_sum]; have S := summable_geometric_of_lt_one q0.le q1
           have H := S.sum_le_tsum (t.image shell) (fun j _ ↦ pow_nonneg q0.le j)
           rw [tsum_geometric_of_lt_one q0.le q1] at H
           dsimp [C]
           have := mul_le_mul_of_nonneg_left H (show 0≤9/r^2*(R^2/R^k) by positivity)
           linarith

end
end MetaMathlibExt
