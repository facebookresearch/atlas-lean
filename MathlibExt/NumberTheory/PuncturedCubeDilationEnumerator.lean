/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
open Set MeasureTheory Filter
open scoped Topology
noncomputable section

/-- Remove the countable rational grid (all coordinates rational) from the closed unit cube. -/
public def rationalPuncturedCube (n : ℕ) : Set (Fin n → ℝ) :=
  Icc 0 1 \ range (fun q : Fin n → ℚ ↦ fun i ↦ (q i : ℝ))

/-- For a positive dilation factor, count integer points by testing their inverse dilates. -/
public def puncturedCount (n : ℕ) (r : ℝ) : ℕ :=
  Set.ncard {z : Fin n → ℤ | (fun i ↦ (z i : ℝ)/r) ∈ rationalPuncturedCube n}

open Classical in
private lemma count (n : ℕ) (r : ℝ) (hr : 0 < r) :
    puncturedCount n r = if Irrational r then (⌊r⌋₊+1)^n-1 else 0 := by
  classical
  by_cases ir : Irrational r
  · let box := Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (0 : ℤ) ⌊r⌋)
    have he : {z : Fin n → ℤ | (fun i ↦ (z i : ℝ)/r) ∈ rationalPuncturedCube n} =
        (↑(box.erase 0) : Set _) := by
      ext z; change ((0 ≤ fun i ↦ (z i : ℝ)/r) ∧ (fun i ↦ (z i : ℝ)/r) ≤ 1) ∧ _ ↔ _
      simp only [Finset.mem_coe,Finset.mem_erase,box,Fintype.mem_piFinset,Finset.mem_Icc]
      constructor
      · rintro ⟨⟨lo,hi⟩,hn⟩; refine ⟨?_,fun i ↦ ⟨?_,?_⟩⟩
        · rintro rfl; exact hn ⟨0,by ext; simp⟩
        · exact_mod_cast (show (0:ℝ)≤z i by simpa using (le_div_iff₀ hr).mp (lo i))
        · apply Int.le_floor.mpr; simpa using (div_le_iff₀ hr).mp (hi i)
      · rintro ⟨nz,h⟩; refine ⟨⟨fun i ↦ ?_,fun i ↦ ?_⟩,?_⟩
        · apply div_nonneg _ hr.le; exact_mod_cast (h i).1
        · apply (div_le_iff₀ hr).mpr; simpa using Int.le_floor.mp (h i).2
        · rintro ⟨q,eq⟩; obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
          exact (ir.intCast_div hi).ne_rat (q i) (congrFun eq i).symm
    have h0 : (0 : Fin n → ℤ) ∈ box := by simp [box,Int.floor_nonneg.mpr hr.le]
    rw [puncturedCount,he,Set.ncard_coe_finset,Finset.card_erase_of_mem h0,ite_eq_left ir]
    simp [box,Fintype.card_piFinset,Int.card_Icc,← Int.natCast_floor_eq_floor hr.le]
  · obtain ⟨q,rfl⟩ := exists_rat_of_not_irrational ir
    have he : {z : Fin n → ℤ | (fun i ↦ (z i : ℝ)/(q:ℝ)) ∈ rationalPuncturedCube n} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr; intro z hz
      exact hz.2 ⟨fun i ↦ (z i : ℚ)/q,by ext; simp⟩
    rw [puncturedCount,he,Set.ncard_empty,ite_eq_right ir]

private def upper (n : ℕ) (r : ℝ) := (((⌊r⌋₊ : ℝ)+1)/r)^n - (r⁻¹)^n
private def ratio (n : ℕ) (r : ℝ) := (puncturedCount n r : ℝ)/r^n
open Classical in
private lemma ratio_eq (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ratio n r = if Irrational r then upper n r else 0 := by
  classical
  unfold ratio; rw [count _ _ hr]; split
  · rw [Nat.cast_sub (one_le_pow₀ (by omega) : 1≤(⌊r⌋₊+1)^n)]; push_cast
    simp [upper,div_pow,sub_div,inv_pow,one_div]
  · simp

private lemma ends (n : ℕ) (hn : 0 < n) :
    liminf (ratio n) atTop = 0 ∧ limsup (ratio n) atTop = 1 := by
  classical
  have hu : Tendsto (upper n) atTop (𝓝 1) := by
    have h : Tendsto (fun r : ℝ ↦ ((⌊r⌋₊:ℝ)+1)/r) atTop (𝓝 1) := by
      simpa only [add_div,one_div,add_zero] using tendsto_nat_floor_div_atTop.add
        (tendsto_inv_atTop_zero (𝕜 := ℝ))
    unfold upper; simpa [hn.ne'] using (h.pow n).sub ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow n)
  have lb : ∀ᶠ r in atTop, 0≤ratio n r := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact div_nonneg (Nat.cast_nonneg _) (by positivity)
  have le : ratio n ≤ᶠ[atTop] upper n := by
    filter_upwards [eventually_gt_atTop (0:ℝ),
      hu.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))] with r hr h
    rw [ratio_eq n hr]; split <;> first | rfl | exact h.le
  have ub : atTop.IsBoundedUnder (· ≤ ·) (ratio n) :=
    isBoundedUnder_of_eventually_le (le.trans (hu.eventually (ge_mem_nhds (by norm_num : (1:ℝ)<2))))
  have low := isBoundedUnder_of_eventually_ge lb
  have li : liminf (ratio n) atTop ≤ 0 := by
    apply liminf_le_of_frequently_le _ low
    rw [frequently_atTop]; intro a; obtain ⟨m,hm⟩ := exists_nat_gt (max a 0)
    refine ⟨m,by grind,?_⟩; rw [ratio_eq n (by grind),ite_eq_right (Nat.not_irrational m)]
  let v (m : ℕ) : ℝ := m + Real.sqrt 2
  have hv : Tendsto v atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have ev : (ratio n) ∘ v = (upper n) ∘ v := by
    funext m; apply (ratio_eq n (show 0<v m by dsimp [v]; positivity)).trans
    exact ite_eq_left (irrational_sqrt_two.natCast_add m)
  have hl := hv.limsup_comp_le_limsup (u := ratio n) (isCoboundedUnder_le_of_eventually_le _
    (show ∀ᶠ x in map v atTop, 0 ≤ ratio n x from hv.eventually lb)) ub
  rw [ev,(hu.comp hv).limsup_eq] at hl
  exact ⟨le_antisymm li (le_liminf_of_le ub.isCoboundedUnder_ge lb),le_antisymm
    ((limsup_le_limsup le low.isCoboundedUnder_le hu.isBoundedUnder_le).trans hu.limsup_eq.le) hl⟩

open Classical in
/-- **Exact lattice counts in positive dilations of the cube with its rational grid removed.**
Let $S\subset[0,1]^n$, $n\ge1$, be the unit cube with its points of rational coordinates removed; it
has volume $1$. For $r>0$ the number of $z\in\mathbb Z^n$ with $z/r\in S$ is $(\lfloor
r\rfloor+1)^n-1$ if $r$ is irrational and $0$ if $r$ is rational, so the count divided by $r^n$ has
$\liminf$ $0$ and $\limsup$ $1$.

Source: Pete L. Clark, *Geometry of Numbers with Applications to Number Theory*, §2.4,
worked example, p. 17, <https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/geometryofnumbers.pdf#page=17>. The positive rational/irrational dichotomy, exact formula and extremal limits refine Clark's integer-count and irrational-growth comparison. -/
public theorem punctured_cube_dilation_enumerator (n : ℕ) (hn : 0 < n) :
    volume (rationalPuncturedCube n)=1 ∧
    (∀ r : ℝ, 0 < r → puncturedCount n r = if Irrational r then (⌊r⌋₊+1)^n-1 else 0) ∧
    liminf (fun r : ℝ ↦ (puncturedCount n r : ℝ)/r^n) atTop=0 ∧
    limsup (fun r : ℝ ↦ (puncturedCount n r : ℝ)/r^n) atTop=1 := by
  classical
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  refine ⟨?_,count n,(ends n hn).1,(ends n hn).2⟩
  rw [rationalPuncturedCube,measure_sdiff_null ((Set.countable_range _).measure_zero _),
    Real.volume_Icc_pi]
  simp

end
end MetaMathlibExt
