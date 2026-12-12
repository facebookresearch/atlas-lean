/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset Filter
open scoped BigOperators Topology

/-- **When independent cube noise can make a score increasing.**
For a real table on finitely many bits, call a coordinate active if it belongs to a
nonzero Walsh term. Some retention in $(0,1]$ makes the noisy table nondecreasing on
every oriented edge exactly when the singleton coefficient of every active coordinate
is positive. In that case every sufficiently small positive retention works. Retention
zero is excluded: it makes every table constant, even one with no positive singleton.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.40, p. 53, gives the independent-coordinate cube noise law.
The criterion for monotonicity after positive smoothing is proved here. -/
theorem noise_monotone_onset {n : ℕ} (f : BoolCube n → ℝ) :
    let inc := fun (g : BoolCube n → ℝ) => ∀ i x,0≤cubeVal (x i)*(g x-g (flipCoord x i))
    let active := fun i => ∃ S : Finset (Fin n),i∈S ∧ boolFourierCoeff n f S≠0
    ((∃ r∈Set.Ioc (0:ℝ) 1,inc (boolNoiseOp r f)) ↔ ∀ i,active i → 0<boolFourierCoeff n f {i}) ∧
      ((∀ i,active i → 0<boolFourierCoeff n f {i}) →
        ∃ ε : ℝ, 0<ε ∧ ∀ r∈Set.Ioo 0 ε,inc (boolNoiseOp r f)) := by
  classical
  intro inc active
  let c := boolFourierCoeff n f
  let D := fun (i : Fin n) (x : BoolCube n) (r : ℝ) =>
    ∑ S : Finset (Fin n), if i∈S then r^(S.card-1)*c S*cubeChi n (S.erase i) x else 0
  have edge i x r : cubeVal (x i)*(boolNoiseOp r f x-boolNoiseOp r f (flipCoord x i))=
      2*r*D i x r := by
    rw [boolNoiseOp_eq_sum,boolNoiseOp_eq_sum,←sum_sub_distrib,mul_sum]; dsimp only [D]
    rw [mul_sum]
    apply sum_congr rfl; intro S _; rw [cubeChi_flipCoord]; by_cases hi : i∈S
    · simp only [hi,ite_true]; have mon : cubeChi n S x=cubeVal (x i)*cubeChi n (S.erase i) x :=
        (mul_prod_erase S (fun j => cubeVal (x j)) hi).symm
      have pow : r^S.card=r*r^(S.card-1) := by
        rw [←pow_succ']; congr 1; have := card_pos.mpr ⟨i,hi⟩; omega
      rw [pow,mon]; change _=2*r*(r^(S.card-1)*boolFourierCoeff n f S*cubeChi n (S.erase i) x)
      linear_combination (2*r*r^(S.card-1)*boolFourierCoeff n f S*cubeChi n (S.erase i)
        x)*cubeVal_mul_self (x i)
    · simp [hi]
  have lim i x : D i x 0=c {i} := by
    dsimp only [D]; rw [sum_eq_single {i}]
    · simp
    · intro S _ ne; by_cases hi : i∈S
      · have big : 1<S.card := by
          by_contra! le
          have h := eq_of_subset_of_card_le (singleton_subset_iff.mpr hi) (by simpa using le)
          exact ne h.symm
        simp [hi,zero_pow (show S.card-1≠0 by omega)]
      · simp [hi]
    · simp
  have suff (pos : ∀ i,active i → 0<c {i}) : ∃ ε : ℝ, 0<ε ∧ ∀ r∈Set.Ioo 0 ε,
    inc (boolNoiseOp r f) := by
    have each i x : ∀ᶠ r in 𝓝 (0:ℝ),0≤D i x r := by
      by_cases a : active i
      · have cont : Continuous (D i x) := by
          dsimp only [D]; apply continuous_finsetSum; intro S _; split_ifs <;> fun_prop
        have h0 : 0<D i x 0 := by rw [lim]; exact pos i a
        exact cont.continuousAt.eventually (le_mem_nhds h0)
      · have z S (h : i∈S) : c S=0 := by_contra fun ne => a ⟨S,h,ne⟩
        exact Eventually.of_forall fun r => by
          dsimp only [D]; apply sum_nonneg; intro S _; split_ifs with h
          · simp [z _ h]
          · rfl
    have all : ∀ᶠ r in 𝓝 (0:ℝ),∀ i x,
      0≤D i x r := eventually_all.mpr fun i => eventually_all.mpr (each i)
    obtain ⟨ε,pe,nb⟩ := Metric.mem_nhds_iff.mp all
    refine ⟨ε,pe,fun r hr i x => ?_⟩; rw [edge]; exact mul_nonneg (mul_pos two_pos hr.1).le
      (nb (show r∈Metric.ball (0:ℝ) ε by simpa [Real.dist_eq,abs_of_pos hr.1] using hr.2) i x)
  refine ⟨⟨?_,fun h => ?_⟩,suff⟩
  · rintro ⟨r,hr,h⟩ i ⟨S,hi,nz⟩; let g := boolNoiseOp r f
    let u := fun x => cubeVal (x i)*(g x-g (flipCoord x i))
    have non x : 0≤u x := h i x
    have avg : (∑ x,u x)=2*(∑ x,g x*cubeVal (x i)) := by
      dsimp only [u]; simp_rw [mul_sub,sum_sub_distrib]; have perm := sum_comp_flipCoord
        (fun x => cubeVal (x i)*g (flipCoord x i)) i
      simp only [flipCoord_apply_self,cubeVal_not,flipCoord_flipCoord,neg_mul,
        sum_neg_distrib] at perm
      rw [sum_congr rfl (fun x (_ : x∈univ) => mul_comm (g x) (cubeVal (x i)))]
      linarith only [perm]
    have scale : (∑ x,u x)=2*(2:ℝ)^n*(r*c {i}) := by
      have mapped := boolFourierCoeff_boolNoiseOp r f {i}
      change boolFourierCoeff n g {i}=_ at mapped
      rw [boolFourierCoeff_eq_sum_div_two_pow] at mapped
      simp only [cubeChi_singleton,card_singleton,pow_one] at mapped
      rw [avg]; dsimp only [c]; field_simp at mapped; linarith only [mapped]
    by_contra! bad
    have v : (∑ x,u x)≤0 := by
      rw [scale]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonneg_of_nonpos hr.1.le bad)
    have zero := (sum_eq_zero_iff_of_nonneg (fun x _ => non x)).mp (le_antisymm v (sum_nonneg fun x
      _ => non x))
    have flat : (fun x => (g x-g (flipCoord x i))/2)=fun _ => 0 := by
      funext x; have e := zero x (mem_univ _); change cubeVal (x i)*_=0 at e
      rw [(mul_eq_zero.mp e).resolve_left (cubeVal_ne_zero _),zero_div]
    have e := boolFourierCoeff_derivative g i S; rw [flat,boolFourierCoeff_zero,ite_eq_left hi] at e
    have eq := boolFourierCoeff_boolNoiseOp r f S
    exact nz ((mul_eq_zero.mp (eq.symm.trans e.symm)).resolve_left (pow_ne_zero _ hr.1.ne'))
  · obtain ⟨ε,pe,hε⟩ := suff h; let r := min (ε/2) (1/2:ℝ)
    have pr : 0<r := lt_min (half_pos pe) (by norm_num)
    exact ⟨r,⟨pr,(min_le_right ..).trans (by norm_num)⟩,hε r ⟨pr,
      (min_le_left ..).trans_lt (half_lt_self pe)⟩⟩

end BooleanCube
