/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators

namespace InformationTheory

open Finset Real

private lemma collision {X : Type*} [Fintype X] [DecidableEq X] (N : ℕ) (hn : 0 < N)
    (x z : X) (hz : z ≠ x) : (∑ f : X → Fin N, if f x = f z then (1:ℝ) else 0) =
      Fintype.card (X → Fin N) / (N:ℝ) := by
  classical
  let e := Equiv.piSplitAt x (fun _ : X => Fin N)
  let F := fun u : Fin N × ({i : X // i ≠ x} → Fin N) =>
    if u.1 = u.2 ⟨z,hz⟩ then (1:ℝ) else 0
  change (∑ f, F (e f)) = _
  rw [e.sum_comp,Fintype.sum_prod_type,sum_comm]
  simp only [F,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul,mul_one]
  rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]; field_simp

/-- **One-shot Slepian–Wolf compression.** Let $p$ be the law of side information $Y$ on a
finite alphabet, and let the finite source $X$ have conditional probabilities $W(y,x)$ given
$Y=y$. For $k\ge0$ bits and slack $\tau>0$ there are an encoder depending only on $X$ and a
decoder observing its message and $Y$ whose probability of reconstruction error is at most
$\Pr[W(Y,X)\le 2^{\tau-k}]+2^{-\tau}$. Allowing the encoder to see $Y$ as well cannot
increase the minimum error. A failure report counts as a reconstruction error.
The proof does not require positivity of the slack.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §11.5, Theorem 11.13, pp. 223–224, for the one-shot bound and the
comparison of encoders. This finite-alphabet statement uses positive slack, as in the related
Theorem 11.10 on p. 222; Theorem 11.13 itself displays the bound without specifying its slack
range.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem decoder_only_binning_bound {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (p : Y → ℝ) (W : Y → X → ℝ) (hp : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1)
    (hw : ∀ y x, 0 ≤ W y x) (hw1 : ∀ y, ∑ x, W y x = 1) (k : ℕ) {τ : ℝ} (_hτ : 0 < τ) :
    let N := 2^k
    let err := fun (f : Y → X → Fin N) (g : Y → Fin N → Option X) =>
      ∑ y, p y * ∑ x, if g y (f y x) = some x then 0 else W y x
    (⨅ f, ⨅ g, err f g) ≤ (⨅ (f : X → Fin N), ⨅ g, err (fun _ => f) g) ∧
      ∃ (f : X → Fin N) (g : Y → Fin N → Option X), err (fun _ => f) g ≤
        (∑ y, p y * ∑ x, if W y x ≤ (2:ℝ)^τ/N then W y x else 0) + (2:ℝ)^(-τ) := by
  classical
  intro N err
  have hn : 0 < N := by dsimp [N]; positivity
  have ne : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hn
  let B := Fintype.card (X → Fin N)
  have bpos : 0 < (B:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let c := (2:ℝ)^τ/N
  let a := (2:ℝ)^(-τ)
  have cp : 0 < c := by dsimp [c]; positivity
  have ident : 1/c/N = a := by dsimp [c,a]; rw [rpow_neg (by norm_num : (0:ℝ) ≤ 2)]; field_simp
  let S := fun y => univ.filter fun x => c < W y x
  have size (y) : ((S y).card:ℝ) ≤ 1/c := by
    rw [le_div_iff₀ cp,← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum fun x hx => (mem_filter.mp hx).2.le).trans ((sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun x _ _ => hw y x)).trans_eq (hw1 y))
  let dec := fun (f : X → Fin N) y b => if h : ∃ x ∈ S y, f x = b then some h.choose else none
  have good (f : X → Fin N) y x (hx : x ∈ S y) :
      (if dec f y (f x) = some x then (0:ℝ) else 1) ≤
        ∑ z ∈ (S y).erase x, if f x = f z then (1:ℝ) else 0 := by
    have h : ∃ z ∈ S y, f z = f x := ⟨x,hx,rfl⟩
    by_cases he : h.choose = x
    · simp [dec,h,he]
    · have hm := mem_erase.mpr ⟨he,h.choose_spec.1⟩
      have hle := single_le_sum (f := fun z => if f x = f z then (1:ℝ) else 0)
        (fun z _ => by split <;> norm_num) hm
      simpa [dec,h,he,h.choose_spec.2] using hle
  have avg y x : (∑ f : X → Fin N, if dec f y (f x) = some x then (0:ℝ) else 1) ≤
      B*((if W y x ≤ c then 1 else 0)+a) := by
    by_cases hx : x ∈ S y
    · have h := sum_le_sum (s := univ) fun f _ => good f y x hx
      rw [sum_comm] at h
      have he := sum_congr (s₁ := (S y).erase x) rfl
        (fun z hz => collision N hn x z (mem_erase.mp hz).1)
      rw [he,sum_const,nsmul_eq_mul] at h
      have hcard : (((S y).erase x).card:ℝ) ≤ 1/c :=
        (Nat.cast_le.mpr (card_le_card (erase_subset _ _))).trans (size y)
      rw [ite_eq_right (not_le.mpr (mem_filter.mp hx).2),zero_add]
      apply h.trans; change _ * ((B:ℝ)/N) ≤ _; rw [← ident]
      calc _ ≤ (1/c)*((B:ℝ)/N) := by gcongr
           _ = _ := by ring
    · have he : W y x ≤ c := le_of_not_gt (fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩))
      rw [ite_eq_left he]; calc
        _ ≤ ∑ _f : X → Fin N, (1:ℝ) := sum_le_sum fun f _ => by split <;> norm_num
        _ ≤ _ := by
          rw [sum_const,card_univ,nsmul_eq_mul,mul_one]
          exact le_mul_of_one_le_right bpos.le
            (le_add_of_nonneg_right (rpow_nonneg (by norm_num) _))
  let cost := fun f => err (fun _ => f) (dec f)
  obtain ⟨f,_,best⟩ := exists_min_image (univ : Finset (X → Fin N)) cost univ_nonempty
  have nonneg (F g) : 0 ≤ err F g := sum_nonneg fun y _ => mul_nonneg (hp y)
    (sum_nonneg fun x _ => by split <;> simp [hw])
  constructor
  · refine le_ciInf (fun f => le_ciInf fun g => ?_)
    exact (ciInf_le (show BddBelow (Set.range fun F => ⨅ g, err F g) from
      ⟨0,fun _ ⟨F,h⟩ => h ▸ le_ciInf (fun g => nonneg F g)⟩) (fun _ => f)).trans
        (ciInf_le ⟨0,fun _ ⟨g,h⟩ => h ▸ nonneg _ g⟩ g)
  · refine ⟨f,dec f,?_⟩
    have hmin := sum_le_sum (s := univ) fun f' hf' => best f' hf'
    rw [sum_const,nsmul_eq_mul] at hmin
    let wt := fun y x => p y * W y x
    have form (f') : cost f' =
        ∑ y, ∑ x, wt y x*(if dec f' y (f' x) = some x then (0:ℝ) else 1) := by
      dsimp [cost,err,wt]; simp [mul_sum,mul_ite]
    simp_rw [form] at hmin
    have swap : (∑ f', ∑ y, ∑ x, wt y x*(if dec f' y (f' x) = some x then (0:ℝ) else 1)) =
        ∑ y, ∑ x, wt y x*∑ f', (if dec f' y (f' x) = some x then (0:ℝ) else 1) := by
      rw [sum_comm]; apply sum_congr rfl; intro y _; simp only [mul_sum]; rw [sum_comm]
    have ha := sum_le_sum (s := univ) fun y _ => sum_le_sum (s := univ) fun x _ =>
      mul_le_mul_of_nonneg_left (avg y x) (show 0 ≤ wt y x from mul_nonneg (hp y) (hw y x))
    have target : (∑ y, ∑ x, wt y x*(B*((if W y x ≤ c then 1 else 0)+a))) =
        B*((∑ y, p y*∑ x, if W y x ≤ c then W y x else 0)+a) := by
      have alg y x : wt y x*(B*((if W y x ≤ c then 1 else 0)+a)) =
          B*(p y*(if W y x ≤ c then W y x else 0) + (p y*a)*W y x) := by
        dsimp only [wt]; split <;> ring
      simp_rw [alg]; simp only [← mul_sum,sum_add_distrib,hw1,mul_one,← sum_mul,hp1,one_mul]
    rw [swap] at hmin
    have hh := (hmin.trans ha).trans_eq target
    apply (mul_le_mul_iff_right₀ bpos).mp
    simpa only [B,card_univ,← form] using hh

end InformationTheory
