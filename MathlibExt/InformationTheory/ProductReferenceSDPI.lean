/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.LogSum
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real
universe u

private noncomputable def rel {X : Type u} [Fintype X] (p q : X → ℝ) :=
  ∑ x, p x * log (p x / q x)

private lemma splitRel {X Y : Type u} [Fintype X] [Fintype Y] (p q : X → ℝ)
    (B : X → Y → ℝ) (s : Y → ℝ) (pp : ∀ x, 0 < p x) (qp : ∀ x, 0 < q x)
    (bp : ∀ x y, 0 < B x y) (sp : ∀ y, 0 < s y) (bn : ∀ x, ∑ y, B x y = 1) :
    rel (fun z : X × Y => p z.1 * B z.1 z.2) (fun z => q z.1 * s z.2) =
      rel p q + ∑ x, p x * rel (B x) s := by
  dsimp only [rel]; rw [Fintype.sum_prod_type,← sum_add_distrib]; apply sum_congr rfl; intro x _
  have atom y : p x*B x y*log (p x*B x y/(q x*s y)) =
      B x y*(p x*log (p x/q x))+p x*(B x y*log (B x y/s y)) := by
    rw [mul_div_mul_comm,log_mul (div_pos (pp _) (qp _)).ne' (div_pos (bp _ _) (sp _)).ne']; ring
  simp_rw [atom,sum_add_distrib,← sum_mul,← mul_sum,bn,one_mul]

/-- **Fixed-reference relative-entropy contraction tensorizes for independent uses.**
Let $W$ be a strictly positive finite channel and $q$ a positive reference input law.
A real constant $c$ contracts KL from $q$ for every positive alternative input law if and
only if it contracts KL for the parallel channel $W\otimes W$ from $q\otimes q$ for every
positive joint input law. The alternative coordinates may be dependent. Both alphabets are
finite and nonempty, and both divergences are in nats. A joint alternative is written by
its first marginal and its second-coordinate conditional law, without any factorization
assumption beyond the probability chain rule.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §33.4, Proposition 33.11 and its two-use proof, pp. 638–639. The proposition
states tensorization of the fixed-reference KL coefficient for repeated channels. The
two-coordinate equivalence for every real candidate bound with strictly positive finite laws and
transitions is proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem product_reference_sdpi {X Y : Type u} [Fintype X] [Nonempty X] [Fintype Y]
    (q : X → ℝ) (W : X → Y → ℝ) (qp : ∀ x, 0 < q x) (qn : ∑ x, q x = 1)
    (wp : ∀ x y, 0 < W x y) (wn : ∀ x, ∑ y, W x y = 1) (c : ℝ) :
    let D := fun {T : Type u} [Fintype T] (a b : T → ℝ) => ∑ i, a i * log (a i / b i)
    let K := fun (p : X → ℝ) y => ∑ x, p x * W x y
    let law := fun p : X → ℝ => (∀ x, 0 < p x) ∧ (∑ x, p x) = 1
    let j := fun (a : X → ℝ) (b : X → X → ℝ) (i : X × X) => a i.1 * b i.1 i.2
    let o := fun (a : X → ℝ) (b : X → X → ℝ) (i : Y × Y) => ∑ x, a x * W x i.1 * K (b x) i.2
    (∀ p, law p → D (K p) (K q) ≤ c * D p q) ↔
      ∀ a b, law a → (∀ x, law (b x)) →
        D (o a b) (fun i => K q i.1 * K q i.2) ≤ c * D (j a b) (fun i => q i.1 * q i.2) := by
  intro D K law j o
  have outp p (pp : ∀ x, 0 < p x) y : 0<K p y :=
    sum_pos (fun x _ => mul_pos (pp _) (wp _ _)) univ_nonempty
  have outn p (pn : ∑ x, p x=1) : ∑ y, K p y=1 := by
    dsimp only [K]
    rw [sum_comm]
    simp_rw [← mul_sum,wn,mul_one,pn]
  constructor
  · intro H a b ha hb
    let u := fun y x => a x*W x y/K a y
    let B := fun y z => ∑ x, u y x*K (b x) z
    have up y x : 0<u y x := div_pos (mul_pos (ha.1 _) (wp _ _)) (outp a ha.1 _)
    have un y : ∑ x,u y x=1 := by dsimp only [u]; rw [← sum_div]; exact div_self (outp a ha.1 y).ne'
    have bp y z : 0<B y z := sum_pos (fun x _ => mul_pos (up _ _) (outp _ (hb x).1 z)) univ_nonempty
    have bn y : ∑ z,B y z=1 := by
      dsimp only [B]
      rw [sum_comm]
      simp_rw [← mul_sum,outn _ (hb _).2,mul_one,un]
    have fact y z : K a y*B y z=o a b (y,z) := by
      dsimp only [B,u,o]
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      field_simp [(outp a ha.1 y).ne']
    have convex y : rel (B y) (K q) ≤ ∑ x, u y x*rel (K (b x)) (K q) := by
      have atom z := sum_mul_log_sum_div_sum_le_sum_mul_log_div univ
        (fun x => u y x*K (b x) z) (fun x => u y x*K q z)
        (fun x _ => (mul_pos (up _ _) (outp _ (hb x).1 z)).le)
        (fun x _ => mul_pos (up _ _) (outp _ qp z))
      have s z : (∑ x, u y x*K q z)=K q z := by rw [← sum_mul,un,one_mul]
      have ratio x z : u y x*K (b x) z/(u y x*K q z)=K (b x) z/K q z := by field_simp [(up y x).ne']
      simp only [ratio,s,mul_assoc] at atom
      dsimp only [rel,B]
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_le_sum fun z _ => atom z
    have rem : (∑ y, K a y*rel (B y) (K q)) ≤ c*∑ x,a x*rel (b x) q := by
      calc _ ≤ ∑ y, K a y*∑ x,u y x*(c*rel (b x) q) := sum_le_sum fun y _ =>
             mul_le_mul_of_nonneg_left ((convex y).trans (sum_le_sum fun x _ =>
               mul_le_mul_of_nonneg_left (H (b x) (hb x)) (up y x).le)) (outp a ha.1 y).le
           _ = _ := by
             simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro x _
             have eq y : K a y*(u y x*(c*rel (b x) q))=W x y*(c*(a x*rel (b x) q)) := by
               dsimp [u]
               field_simp [(outp a ha.1 _).ne']
             simp_rw [eq,← sum_mul,wn,one_mul]
    have eq : o a b = fun i : Y × Y => K a i.1*B i.1 i.2 := funext fun i => (fact i.1 i.2).symm
    change rel (o a b) _ ≤ c*rel (j a b) _
    rw [eq,splitRel _ _ B _ (outp a ha.1) (outp q qp) bp (outp q qp) bn,
      splitRel _ _ b _ ha.1 qp (fun x => (hb x).1) qp (fun x => (hb x).2),mul_add]
    exact add_le_add (H a ha) rem
  · intro H a ha
    have eq : o a (fun _ => q)=fun i : Y × Y => K a i.1*K q i.2 := by
      funext i
      dsimp [o,K]
      rw [sum_mul]
    have bd := H a (fun _ => q) ha (fun _ => ⟨qp,qn⟩)
    change rel (o a (fun _ => q)) (fun i => K q i.1*K q i.2) ≤ c*rel (j a (fun _ => q))
      (fun i => q i.1*q i.2) at bd
    rw [eq,splitRel _ _ (fun _ => K q) _ (outp _ ha.1) (outp _ qp)
      (fun _ => outp _ qp) (outp _ qp) (fun _ => outn _ qn),
      splitRel _ _ (fun _ => q) _ ha.1 qp (fun _ => qp) qp (fun _ => qn)] at bd
    simpa [rel] using bd

end InformationTheory
