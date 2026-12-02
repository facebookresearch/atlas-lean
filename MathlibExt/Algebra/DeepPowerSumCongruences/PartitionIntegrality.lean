/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.DeepPowerSumCongruences.PEquivClass
import MathlibExt.Algebra.DeepPowerSumCongruences.PowerSumExp
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Field.ZMod

/-!
# Integrality of partition class sums

The coefficients of the subset-count polynomial `∏ (1 + T^a)` distinguish the splitting
classes modulo `p`. Acting by these coefficients on the elementary symmetric function expansion
preserves integrality: the action comes from replacing the alphabet by `xᵢ, xᵢ T` and extracting
a coefficient. Interpolation then isolates one splitting class.
-/

namespace MetaMathlibExt

open Polynomial

private noncomputable def tagPoly (R : Type*) [CommSemiring R] (s : Multiset ℕ) : R[X] :=
  (s.map fun a => 1 + X ^ a).prod

@[simp] private theorem tag_zero (R : Type*) [CommSemiring R] : tagPoly R 0 = 1 := by
  simp [tagPoly]

@[simp] private theorem tag_cons (R : Type*) [CommSemiring R] (a : ℕ) (s : Multiset ℕ) :
    tagPoly R (a ::ₘ s) = (1 + X ^ a) * tagPoly R s := by simp [tagPoly]

private theorem tag_coeff_zero (R : Type*) [CommSemiring R] {s : Multiset ℕ}
    (hs : ∀ a ∈ s, 0 < a) : (tagPoly R s).coeff 0 = 1 := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have h := hs a (by simp)
    rw [tag_cons, add_mul, one_mul, coeff_add, coeff_X_pow_mul', ite_eq_right (by omega), add_zero]
    exact ih fun i hi => hs i (by simp [hi])

private theorem tag_coeff_first (R : Type*) [CommSemiring R] {k : ℕ} (hk : 0 < k)
    {s : Multiset ℕ} (hs : ∀ a ∈ s, k ≤ a) : (tagPoly R s).coeff k = s.count k := by
  induction s using Multiset.induction with
  | empty => simp [coeff_one, hk.ne']
  | cons a s ih =>
    have ha := hs a (by simp)
    have ht : ∀ i ∈ s, k ≤ i := fun i hi => hs i (by simp [hi])
    rw [tag_cons, add_mul, one_mul, coeff_add, coeff_X_pow_mul', ih ht]
    by_cases h : k = a
    · subst a
      simp [tag_coeff_zero R (fun i hi => hk.trans_le (ht i hi))]
    · simp [show ¬ a ≤ k by omega, h]

private abbrev SplitEq (p : ℕ) := Relation.EqvGen (IsPSplitting p)

private theorem tag_split {p : ℕ} [Fact p.Prime] {s t : Multiset ℕ} (h : SplitEq p s t) :
    tagPoly (ZMod p) s = tagPoly (ZMod p) t := by
  induction h with
  | rel s t h =>
    obtain ⟨u, hu, hm, rfl⟩ := h
    conv_rhs => rw [← Multiset.cons_erase hm, tag_cons]
    simp [tagPoly, add_pow_char, ← pow_mul, mul_comm]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

-- Pack p equal parts into one larger part until every multiplicity is less than p.
private theorem exists_reduced (p : ℕ) [Fact p.Prime] (s : Multiset ℕ) (hs : ∀ a ∈ s, 0 < a) :
    ∃ t, SplitEq p s t ∧ (∀ a ∈ t, 0 < a) ∧ ∀ a, t.count a < p := by
  classical
  by_cases h : ∀ a, s.count a < p
  · exact ⟨s, .refl _, hs, h⟩
  push Not at h
  obtain ⟨a, ha⟩ := h
  have hp := (Fact.out : p.Prime).two_le
  have hap := hs a (Multiset.count_pos.mp (by omega))
  have hle := Multiset.le_count_iff_replicate_le.mp ha
  let r := s - Multiset.replicate p a
  have hr : r + Multiset.replicate p a = s := tsub_add_cancel_of_le hle
  have step : IsPSplitting p s ((p * a) ::ₘ r) :=
    ⟨a, hap, by simp, by simpa using hr.symm⟩
  have hrp : ∀ i ∈ (p * a) ::ₘ r, 0 < i := by
    intro i hi
    rcases Multiset.mem_cons.mp hi with rfl | hi
    · exact Nat.mul_pos (by omega) hap
    · apply hs; rw [← hr]; exact Multiset.mem_add.mpr (.inl hi)
  obtain ⟨t, ht, hpos, hred⟩ := exists_reduced p ((p * a) ::ₘ r) hrp
  exact ⟨t, .trans _ _ _ (.rel _ _ step) ht, hpos, hred⟩
termination_by s.card
decreasing_by
  simp only [Multiset.card_cons]
  rw [Multiset.card_sub hle, Multiset.card_replicate]
  have hb := Multiset.card_le_card hle
  simp only [Multiset.card_replicate] at hb
  omega

-- The first nonconstant coefficient recovers the smallest part and its multiplicity.
-- Cancel one common factor, then recurse on the shorter partition.
private theorem reduced_inj {p : ℕ} [Fact p.Prime] (s t : Multiset ℕ)
    (hs : ∀ a ∈ s, 0 < a) (ht : ∀ a ∈ t, 0 < a)
    (rs : ∀ a, s.count a < p) (rt : ∀ a, t.count a < p)
    (h : tagPoly (ZMod p) s = tagPoly (ZMod p) t) : s = t := by
  classical
  by_cases hem : (s + t).toFinset.Nonempty
  · let k := (s + t).toFinset.min' hem
    have hk := Multiset.mem_toFinset.mp (Finset.min'_mem _ hem)
    have hmin : ∀ a ∈ s + t, k ≤ a := fun a ha => Finset.min'_le _ _ (Multiset.mem_toFinset.mpr ha)
    have hpos : 0 < k := (Multiset.mem_add.mp hk).elim (hs k) (ht k)
    have hc := congrArg (fun f : (ZMod p)[X] => f.coeff k) h
    change (tagPoly _ s).coeff k = (tagPoly _ t).coeff k at hc
    rw [tag_coeff_first _ hpos (fun i hi => hmin i (Multiset.mem_add.mpr (.inl hi))),
      tag_coeff_first _ hpos (fun i hi => hmin i (Multiset.mem_add.mpr (.inr hi))),
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (rs k), Nat.mod_eq_of_lt (rt k)] at hc
    have hmem : k ∈ s ∧ k ∈ t := by
      have hh : k ∈ s ↔ k ∈ t := by rw [← Multiset.count_pos, ← Multiset.count_pos, hc]
      exact (Multiset.mem_add.mp hk).elim (fun a => ⟨a, hh.mp a⟩) (fun b => ⟨hh.mpr b, b⟩)
    have hne : (1 + X ^ k : (ZMod p)[X]) ≠ 0 := by
      intro hz
      have := congrArg (fun f : (ZMod p)[X] => f.coeff 0) hz
      simp [coeff_X_pow, Ne.symm hpos.ne'] at this
    conv at h => lhs; rw [← Multiset.cons_erase hmem.1, tag_cons]
    conv at h => rhs; rw [← Multiset.cons_erase hmem.2, tag_cons]
    have eq := reduced_inj (s.erase k) (t.erase k)
      (fun i hi => hs i (Multiset.mem_of_mem_erase hi))
      (fun i hi => ht i (Multiset.mem_of_mem_erase hi))
      (fun i => (Multiset.count_le_of_le i (Multiset.erase_le _ _)).trans_lt (rs i))
      (fun i => (Multiset.count_le_of_le i (Multiset.erase_le _ _)).trans_lt (rt i))
      (mul_left_cancel₀ hne h)
    simpa [Multiset.cons_erase hmem.1, Multiset.cons_erase hmem.2] using congrArg (k ::ₘ ·) eq
  · have h0 : s + t = 0 := by simpa using Finset.not_nonempty_iff_eq_empty.mp hem
    obtain ⟨h₁, h₂⟩ := add_eq_zero.mp h0
    exact h₁.trans h₂.symm
termination_by s.card
decreasing_by exact Multiset.card_erase_lt_of_mem hmem.1

private theorem split_iff_tag {p : ℕ} [Fact p.Prime] {s t : Multiset ℕ}
    (hs : ∀ a ∈ s, 0 < a) (ht : ∀ a ∈ t, 0 < a) :
    SplitEq p s t ↔ tagPoly (ZMod p) s = tagPoly (ZMod p) t := by
  refine ⟨tag_split, fun h => ?_⟩
  obtain ⟨a, ha, hpa, hra⟩ := exists_reduced p s hs
  obtain ⟨b, hb, hpb, hrb⟩ := exists_reduced p t ht
  obtain rfl := reduced_inj a b hpa hpb hra hrb ((tag_split ha).symm.trans (h.trans (tag_split hb)))
  exact .trans _ _ _ ha (.symm _ _ hb)

private def localRat (p : ℕ) [hp : Fact p.Prime] : Subring ℚ where
  carrier := {q | ¬ p ∣ q.den}
  zero_mem' := by simp [hp.out.not_dvd_one]
  one_mem' := by simp [hp.out.not_dvd_one]
  neg_mem' := fun h => by simpa only [Set.mem_ofPred_eq, Rat.neg_den] using h
  add_mem' := fun {x y} hx hy h => (hp.out.dvd_mul.mp (h.trans (Rat.add_den_dvd x y))).elim hx hy
  mul_mem' := fun {x y} hx hy h => (hp.out.dvd_mul.mp (h.trans (Rat.mul_den_dvd x y))).elim hx hy

private theorem tag_map {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (s : Multiset ℕ) : (tagPoly R s).map f = tagPoly S s := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => simp [ih]

private noncomputable abbrev coord (k : ℕ) (s : Multiset ℕ) := (tagPoly ℤ s).coeff k

private noncomputable def stretch (σ R : Type*) [CommSemiring R] :
    MvPolynomial (σ × Bool) R →+* (MvPolynomial σ R)[X] :=
  MvPolynomial.eval₂Hom (C.comp MvPolynomial.C) fun (i, b) =>
    C (MvPolynomial.X i) * (if b then X else 1)

private theorem stretch_map {σ R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial (σ × Bool) R) :
    (stretch σ R P).map (MvPolynomial.map f) = stretch σ S (MvPolynomial.map f P) := by
  suffices (mapRingHom (MvPolynomial.map f)).comp (stretch σ R) =
      (stretch σ S).comp (MvPolynomial.map f) from DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro r; simp [stretch]
  · rintro ⟨i, b⟩; cases b <;> simp [stretch]

private theorem stretch_psum (σ : Type*) [Fintype σ] (a : ℕ) :
    stretch σ ℚ (MvPolynomial.psum (σ × Bool) ℚ a) =
      C (MvPolynomial.psum σ ℚ a) * (1 + X ^ a) := by
  simp [MvPolynomial.psum, stretch, Fintype.sum_prod_type, mul_pow,
    Finset.sum_add_distrib, mul_add, Finset.sum_mul, add_comm]

private noncomputable def powerPart (σ : Type*) [Fintype σ] (s : Multiset ℕ) :=
  (s.map (MvPolynomial.psum σ ℚ)).prod

private theorem stretch_part (σ : Type*) [Fintype σ] (s : Multiset ℕ) :
    stretch σ ℚ (powerPart (σ × Bool) s) = C (powerPart σ s) * (tagPoly ℤ s).map
      (MvPolynomial.C.comp (Int.castRingHom ℚ)) := by
  rw [tag_map]
  induction s using Multiset.induction with
  | empty => simp [powerPart]
  | cons a s ih =>
    simp only [powerPart, Multiset.map_cons, Multiset.prod_cons] at ih ⊢
    rw [tag_cons, map_mul, stretch_psum, ih, map_mul]
    ring

private noncomputable def weight {n : ℕ} (l : n.Partition) : ℚ :=
  (-1 : ℚ) ^ (n - l.parts.card) /
    (l.parts.toFinset.prod fun a => a ^ l.parts.count a * (l.parts.count a).factorial : ℕ)

private noncomputable def weighted (σ : Type*) [Fintype σ] {n : ℕ} (f : n.Partition → ℚ) :=
  ∑ l, MvPolynomial.C (f l * weight l) * powerPart σ l.parts

private theorem stretch_weighted (σ : Type*) [Fintype σ] {n : ℕ} (f : n.Partition → ℚ) (k : ℕ) :
    (stretch σ ℚ (weighted (σ × Bool) f)).coeff k =
      weighted σ (fun l => (coord k l.parts : ℚ) * f l) := by
  simp only [weighted, map_sum, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_mul, stretch_part]
  simp only [stretch, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, ← mul_assoc, ← map_mul,
    coeff_C_mul, coeff_map, Int.coe_castRingHom, coord]
  simp only [map_mul]
  ring

universe u

-- Weights with an integral signed cycle expansion on every finite alphabet.
private def good (p n : ℕ) [Fact p.Prime] : AddSubgroup (n.Partition → ℚ) where
  carrier := {f | ∀ (σ : Type u) [Fintype σ],
    weighted σ f ∈ (MvPolynomial.map (localRat p).subtype).range}
  zero_mem' := by intro σ _; simp [weighted]
  add_mem' := by
    intro f g hf hg σ _
    convert ((MvPolynomial.map (σ := σ) (localRat p).subtype).range.add_mem (hf σ) (hg σ)) using 1
    simp [weighted, add_mul, Finset.sum_add_distrib]
  neg_mem' := by
    intro f hf σ _
    convert ((MvPolynomial.map (σ := σ) (localRat p).subtype).range.neg_mem (hf σ)) using 1
    simp [weighted, Finset.sum_neg_distrib]

private theorem one_good (p n : ℕ) [Fact p.Prime] : (1 : n.Partition → ℚ) ∈ good.{u} p n := by
  intro σ _
  refine ⟨MvPolynomial.esymm σ (localRat p) n, ?_⟩
  simp only [MvPolynomial.map_esymm, esymm_eq_sum_partitions, weighted, Pi.one_apply, one_mul,
    MvPolynomial.smul_eq_C_mul, weight, powerPart]

-- Only multipliers preserving all good weights form a ring; the good weights themselves
-- are not assumed closed under pointwise multiplication.
private def operators (p n : ℕ) [Fact p.Prime] : Subring (n.Partition → ℚ) where
  carrier := {a | ∀ f ∈ good.{u} p n, a * f ∈ good.{u} p n}
  zero_mem' := by intro f _; simp
  one_mem' := by intro f hf; simpa using hf
  add_mem' := by
    intro a b ha hb f hf
    simpa only [add_mul] using (good.{u} p n).add_mem (ha f hf) (hb f hf)
  neg_mem' := by
    intro a ha f hf
    simpa only [neg_mul] using (good.{u} p n).neg_mem (ha f hf)
  mul_mem' := by
    intro a b ha hb f hf
    simpa only [mul_assoc] using ha (b * f) (hb f hf)

private theorem coord_operator (p n k : ℕ) [Fact p.Prime] :
    (fun l : n.Partition => (coord k l.parts : ℚ)) ∈ operators.{u} p n := by
  intro f hf σ _
  obtain ⟨P, hP⟩ := hf (σ × Bool)
  refine ⟨(stretch σ (localRat p) P).coeff k, ?_⟩
  rw [← coeff_map, stretch_map, hP, stretch_weighted]
  rfl

private theorem const_operator (p n : ℕ) [Fact p.Prime] {q : ℚ} (hq : q ∈ localRat p) :
    (fun _ : n.Partition => q) ∈ operators.{u} p n := by
  intro f hf σ _
  obtain ⟨P, hP⟩ := hf σ
  refine ⟨MvPolynomial.C (⟨q, hq⟩ : localRat p) * P, ?_⟩
  rw [map_mul, MvPolynomial.map_C, hP]
  simp [weighted, Finset.mul_sum, mul_assoc]

private theorem distinguish {p n : ℕ} [Fact p.Prime] {x y : n.Partition}
    (h : ¬ SplitEq p x.parts y.parts) :
    ∃ k, ¬ (p : ℤ) ∣ coord k x.parts - coord k y.parts := by
  have ht := (split_iff_tag (p := p) (fun _ => x.parts_pos) (fun _ => y.parts_pos)).not.mp h
  contrapose! ht
  ext k
  rw [← tag_map (Int.castRingHom (ZMod p)) x.parts, ← tag_map (Int.castRingHom (ZMod p)) y.parts,
    coeff_map, coeff_map]
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mpr (dvd_neg.mp (by simpa using ht k))

private theorem separating_factor {p n : ℕ} [Fact p.Prime] {x y : n.Partition}
    (h : ¬ SplitEq p x.parts y.parts) :
    ∃ a ∈ operators.{u} p n, a x = 1 ∧ a y = 0 := by
  obtain ⟨k, hk⟩ := distinguish h
  let d := coord k x.parts - coord k y.parts
  change ¬ (p : ℤ) ∣ d at hk
  have hd : d ≠ 0 := fun hz => hk (hz ▸ dvd_zero _)
  have hu : (d : ℚ)⁻¹ ∈ localRat p := by
    change ¬ p ∣ ((d : ℚ)⁻¹).den
    rwa [Rat.den_inv_of_ne_zero (Int.cast_ne_zero.mpr hd), Rat.num_intCast, ← Int.natCast_dvd]
  let w : n.Partition → ℚ := fun l => coord k l.parts
  let b : n.Partition → ℚ := fun _ => coord k y.parts
  let v : n.Partition → ℚ := fun _ => (d : ℚ)⁻¹
  have hb : b ∈ operators.{u} p n := const_operator _ _ (intCast_mem (localRat p) _)
  refine ⟨(w - b) * v, (operators.{u} p n).mul_mem ((operators.{u} p n).sub_mem
    (coord_operator p n k) hb) (const_operator p n hu), ?_, by simp [w, b, v]⟩
  · change (_ - _) * (d : ℚ)⁻¹ = 1
    rw [show (coord k x.parts : ℚ) - coord k y.parts = d by simp [d]]
    exact mul_inv_cancel₀ (Int.cast_ne_zero.mpr hd)

-- Interpolate only across the two sides of the cut. Coordinates of two members of the same
-- splitting class need only be congruent, not equal as integers.
open scoped Classical in
private theorem class_operator {p n : ℕ} [Fact p.Prime] (l : n.Partition) :
    ∃ f ∈ operators.{u} p n, ∀ z, f z = if SplitEq p z.parts l.parts then 1 else 0 := by
  classical
  let I := Finset.univ.filter fun x : n.Partition => SplitEq p x.parts l.parts
  let O := Finset.univ \ I
  have sep (x : {x // x ∈ I}) (y : {y // y ∈ O}) : ¬ SplitEq p x.1.parts y.1.parts := by
    intro h
    have hx := (Finset.mem_filter.mp x.2).2
    exact (Finset.mem_sdiff.mp y.2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      .trans _ _ _ (.symm _ _ h) hx⟩)
  choose a ha hx hy using fun (x : {x // x ∈ I}) (y : {y // y ∈ O}) =>
    separating_factor.{u} (sep x y)
  let b (x : {x // x ∈ I}) := ∏ y, a x y
  have bmem x : b x ∈ operators.{u} p n := (operators.{u} p n).prod_mem fun y _ => ha x y
  have b_one x : b x x.1 = 1 := by simp [b, Finset.prod_apply, hx]
  have b_zero x (y : {y // y ∈ O}) : b x y.1 = 0 := by
    simp only [b, Finset.prod_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ y) (hy x y)
  refine ⟨1 - ∏ x, (1 - b x), (operators.{u} p n).sub_mem (operators.{u} p n).one_mem
    ((operators.{u} p n).prod_mem fun x _ => (operators.{u} p n).sub_mem
      (operators.{u} p n).one_mem (bmem x)), ?_⟩
  intro z
  by_cases h : SplitEq p z.parts l.parts
  · have hz : z ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    have H := Finset.prod_eq_zero (s := Finset.univ) (f := fun x => 1 - b x z)
      (Finset.mem_univ (⟨z, hz⟩ : {x // x ∈ I})) (sub_eq_zero.mpr (b_one ⟨z, hz⟩).symm)
    simpa [Finset.prod_apply, h] using H
  · have hz : z ∈ O := by simp [O, I, h]
    have H (x) : b x z = 0 := b_zero x ⟨z, hz⟩
    simp [Finset.prod_apply, H, h]

private theorem class_good (σ : Type u) [Fintype σ] {p n : ℕ} [Fact p.Prime]
    (l : n.Partition) :
    pEquivClassSum σ p l.parts ∈ (MvPolynomial.map (localRat p).subtype).range := by
  classical
  obtain ⟨f, hf, hval⟩ := class_operator.{u} (p := p) l
  have hg : f ∈ good.{u} p n := by simpa using hf 1 (one_good.{u} p n)
  have hw := hg σ
  convert hw using 1
  unfold pEquivClassSum pEquivClass
  rw [l.parts_sum]
  simp only [weighted, Finset.sum_filter, hval, weight, powerPart, MvPolynomial.smul_eq_C_mul]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : Relation.EqvGen (IsPSplitting p) a.parts l.parts <;> simp [SplitEq, ha]

/-- **$g_\lambda$ is $p$-integral.** Let $p$ be a prime, $\sigma$ a finite set of variables and
$\lambda$ a partition of $n$. Every coefficient of the $p$-equivalence class sum $g_\lambda$ in
$\mathbb{Q}[x_i : i \in \sigma]$ is a rational number whose denominator in lowest terms is not
divisible by $p$.

This is the paper's $g_\lambda \in \Lambda_{\mathbb{Z}_{(p)}}$, in finitely many variables.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Proposition 36 (`integers-2024-A46-prop-36`). -/
public theorem pEquivClassSum_coeff_den_not_dvd (σ : Type*) [Fintype σ] {p : ℕ}
    [Fact p.Prime] {n : ℕ} (l : n.Partition) (m : σ →₀ ℕ) :
    ¬ p ∣ ((pEquivClassSum σ p l.parts).coeff m).den := by
  obtain ⟨P, hP⟩ := class_good σ l (p := p)
  rw [← hP, MvPolynomial.coeff_map]
  exact (P.coeff m).property

end MetaMathlibExt
