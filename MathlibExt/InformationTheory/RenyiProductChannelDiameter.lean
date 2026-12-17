/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.Jensen

namespace InformationTheory

open Real Finset

private lemma blend {A Y : Type*} [Fintype A] [Fintype Y] (a : ℝ) (ha : 1 < a)
    (w : A → ℝ) (hw : ∀ j, 0 ≤ w j) (wn : ∑ j, w j = 1) (P Q : A → Y → ℝ)
    (hp : ∀ j y, 0 < P j y) (hq : ∀ j y, 0 < Q j y) :
    let mix := fun (F : A → Y → ℝ) y => ∑ j, w j * F j y
    (∑ y, mix Q y*(mix P y/mix Q y)^a) ≤ ∑ j, w j*∑ y, Q j y*(P j y/Q j y)^a := by
  intro mix
  have ex : ∃ j, 0 < w j := by
    by_contra! h; have le := sum_nonpos (s := univ) fun j _ => h j; linarith
  obtain ⟨j,hj⟩ := ex
  have pos y : 0 < mix Q y := sum_pos' (fun i _ => mul_nonneg (hw i) (hq i y).le)
    ⟨j,mem_univ _,mul_pos hj (hq j y)⟩
  simp_rw [mul_sum]; rw [sum_comm (f := fun i y => w i*(Q i y*(P i y/Q i y)^a))]
  apply sum_le_sum; intro y _
  let v := fun i => w i*Q i y/mix Q y
  have h := (convexOn_rpow ha.le).map_sum_le (w := v) (p := fun i => P i y/Q i y)
    (fun i (_ : i ∈ univ) => div_nonneg (mul_nonneg (hw i) (hq i y).le) (pos y).le)
    (by dsimp only [v]; rw [← sum_div,div_self (pos y).ne'])
    (fun i _ => div_nonneg (hp i y).le (hq i y).le)
  have e i : v i*(P i y/Q i y) = (w i*P i y)/mix Q y := by dsimp [v]; field_simp [(hq i y).ne']
  simp only [smul_eq_mul,e,← sum_div] at h
  refine (mul_le_mul_of_nonneg_left h (pos y).le).trans_eq ?_
  rw [mul_sum]; apply sum_congr rfl; intro i _; dsimp only [v]; field_simp [(pos y).ne']

/-- **Rényi diameter of product channels.** For order $a>1$, consider two memoryless channels on
a finite set of coordinates, with finite nonempty input and output alphabets and strictly
positive transition probabilities. Inputs to the two channels may have different laws, and each
law may correlate different coordinates. The largest Rényi
divergence between their output laws equals the sum of the largest row-to-row divergences for
each coordinate, attained by two deterministic input words. Here the order-$a$ divergence of
$p$ from $q$ is $\log(\sum_y q_y(p_y/q_y)^a)/(a-1)$ in nats.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §7.12, Proposition 7.25, supremum identity (7.81), p. 146,
for finite positive rows and order greater than one.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem renyi_product_channel_diameter {I X Y : Type*} [Fintype I] [DecidableEq I]
    [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] (W V : I → X → Y → ℝ) (hW : ∀ i x y, 0 < W i x y)
    (hV : ∀ i x y, 0 < V i x y) (wn : ∀ i x, ∑ y, W i x y = 1) (vn : ∀ i x, ∑ y, V i x y = 1)
    {a : ℝ} (ha : 1 < a) :
    let mom := fun (p q : Y → ℝ) => ∑ y, q y*(p y/q y)^a
    let block := fun (K : I → X → Y → ℝ) (x : I → X) (y : I → Y) => ∏ i, K i (x i) (y i)
    let out := fun K (p : (I → X) → ℝ) (y : I → Y) => ∑ x, p x*block K x y
    let D := fun (p q : (I → Y) → ℝ) => log (∑ y, q y*(p y/q y)^a)/(a-1)
    ∃ u v : I → X, (∀ i x z, mom (W i x) (V i z) ≤ mom (W i (u i)) (V i (v i))) ∧
      (∀ x, (∑ y, block W x y) = 1 ∧ (∑ y, block V x y) = 1) ∧
      D (block W u) (block V v) = ∑ i, log (mom (W i (u i)) (V i (v i)))/(a-1) ∧
      ∀ p q, (∀ x, 0 ≤ p x) → (∀ x, 0 ≤ q x) → ∑ x, p x = 1 → ∑ x, q x = 1 →
        D (out W p) (out V q) ≤ D (block W u) (block V v) := by
  classical
  intro mom block out D
  have mx i :=
    exists_max_image (univ : Finset (X × X)) (fun k => mom (W i k.1) (V i k.2)) univ_nonempty
  choose k _ top using mx
  let u := fun i => (k i).1; let v := fun i => (k i).2
  have mpos i x z : 0 < mom (W i x) (V i z) := sum_pos (fun y _ =>
    mul_pos (hV _ _ _) (rpow_pos_of_pos (div_pos (hW _ _ _) (hV _ _ _)) _)) univ_nonempty
  let F := fun x z => ∑ y, block V z y*(block W x y/block V z y)^a
  have factor (x z) : F x z = ∏ i, mom (W i (x i)) (V i (z i)) := by
    dsimp [F,block,mom]; rw [Fintype.prod_sum]; apply sum_congr rfl; intro y _
    rw [← prod_div_distrib,
      ← Real.finsetProd_rpow _ _ (fun i _ => (div_pos (hW i _ _) (hV i _ _)).le),
      ← prod_mul_distrib]
  have best i x z := top i (x,z) (mem_univ _)
  refine ⟨u,v,best,fun x => ?_,?_,?_⟩
  · dsimp only [block]; rw [← Fintype.prod_sum,← Fintype.prod_sum]; simp [wn,vn]
  · change log (F u v)/(a-1) = _; rw [factor,log_prod (fun i _ => (mpos i _ _).ne'),sum_div]
  · intro p q hp hq pn qn
    let w := fun x : (I → X) × (I → X) => p x.1*q x.2
    have one : ∑ x, w x = 1 := by
      dsimp [w]; rw [Fintype.sum_prod_type]
      simp only [← mul_sum,qn,mul_one,pn]
    have H := blend a ha w (fun j => mul_nonneg (hp _) (hq _)) one (fun j => block W j.1)
      (fun j => block V j.2) (fun _ _ => prod_pos fun i _ => hW i _ _)
      (fun _ _ => prod_pos fun i _ => hV i _ _)
    have margW y : ∑ j, w j*block W j.1 y = out W p y := by
      dsimp [w,out]; rw [Fintype.sum_prod_type]
      simp only [mul_right_comm (p _) (q _),← mul_sum,qn,mul_one]
    have margV y : ∑ j, w j*block V j.2 y = out V q y := by
      dsimp [w,out]; rw [Fintype.sum_prod_type]
      simp only [mul_assoc,← mul_sum,← sum_mul,pn,one_mul]
    simp only [margW,margV] at H
    have pairBound (j : (I → X) × (I → X)) : F j.1 j.2 ≤ F u v := by
      rw [factor,factor]; exact prod_le_prod₀ (fun i _ => (mpos i _ _).le) (fun i _ => best i _ _)
    have e := sum_le_sum (s := univ) fun j _ =>
      mul_le_mul_of_nonneg_left (pairBound j) (mul_nonneg (hp j.1) (hq j.2))
    change (∑ j, w j*F j.1 j.2) ≤ ∑ j, w j*F u v at e; rw [← sum_mul,one,one_mul] at e
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr ha.le)
    have pos (f : (I → X) → ℝ) (hf : ∀ x, 0 ≤ f x) (fn : ∑ x, f x = 1) : ∃ x, 0 < f x := by
      by_contra! h; have := sum_nonpos (s := univ) fun x _ => h x; linarith
    have op (K) (hk : ∀ i x y, 0 < K i x y) (f : (I → X) → ℝ)
        (hf : ∀ x, 0 ≤ f x) (fn : ∑ x, f x = 1) y : 0 < out K f y := by
      obtain ⟨x,hx⟩  := pos f hf fn
      exact sum_pos' (fun j _ => mul_nonneg (hf _) (prod_pos fun i _ => hk i _ _).le)
        ⟨x,mem_univ _,mul_pos hx (prod_pos fun i _ => hk i _ _)⟩
    exact log_le_log (sum_pos (fun y _ => mul_pos (op V hV q hq qn y)
      (rpow_pos_of_pos (div_pos (op W hW p hp pn y) (op V hV q hq qn y)) _)) univ_nonempty)
      (H.trans e)

end InformationTheory
