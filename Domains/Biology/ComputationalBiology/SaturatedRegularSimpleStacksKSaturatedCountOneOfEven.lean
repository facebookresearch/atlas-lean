/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Number of 1-saturated 2-regular simple stacks on an even number of vertices

For every even natural number `n` with $n \ge 2$, the number of 1-saturated 2-regular simple stacks
on $[n]$ is $LO_1(n) = \frac{(n-2)(n-4)}{9216}(n^4 + 12n^3 + 68n^2 - 288n - 2304)$.

A 1-saturated stack on $n = 2K + 4$ vertices is a saturated stack with $K$ arcs, so it has four
free vertices. The proof counts saturated stacks on an interval by the partner of its first
vertex: the first vertex is free, or it is paired with a vertex `j`, which splits the stack into
a saturated stack inside the arc and a saturated stack to its right. Saturation couples the parts
only through the free vertices that no arc covers, so three counts are tracked together: all
saturated stacks ($a$), those whose uncovered free vertices lie at the first position ($b$), and
those with no uncovered free vertex ($d$). Grouping the stacks by the number $u$ of free vertices
and taking power series in the number of arcs turns the recurrences into
$$A_{u+1} = B_u + X\Bigl(\sum_{i+j=u+1} A_i A_j - A_{u+1}\Bigr),\quad
B_{u+1} = D_u + X\Bigl(\sum_{i+j=u+1} A_i D_j - D_{u+1}\Bigr),\quad
D_{u+1} = X\Bigl(\sum_{i+j=u+1} A_i D_j - D_{u+1}\Bigr),$$
with $A_0 = B_0 = D_0 = 1$. Solving for $u \le 4$ gives
$A_4 = (2X + 12X^2 - 17X^3 + 10X^4 - 2X^5)/(1 - X)^7$, whose coefficient of $X^K$ is the closed
form.

## Main results

* `kSaturatedCount_one_of_even`, under its name in
  `WantedExt.Biology.ComputationalBiology.SaturatedRegularSimpleStacksWanted`: for every even `n`
  with $n \ge 2$, $LO_1(n) = \frac{(n-2)(n-4)}{9216}
  (n^4 + 12n^3 + 68n^2 - 288n - 2304)$.

Source: Q. Guo, Y. Jin, L. H. Sun and M. Weng, *A semi-bijective algorithm for saturated extended
2-regular simple stacks*, arXiv:2112.13087 (2021), Corollary 2, equation (3.7).
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksKSaturatedCountOneOfEven

open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks
open Cslib.Bioinformatics.RNA.Nussinov Cslib.Bioinformatics.RNA.PartitionFunction


/-- Stacks on the interval `[lo, hi)`. -/
private def Stk (lo hi : ℕ) (P : Finset (ℕ × ℕ)) : Prop :=
  (∀ p ∈ P, lo ≤ p.1 ∧ p.1 + 1 < p.2 ∧ p.2 < hi) ∧
  (∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
  ∀ p ∈ P, ∀ q ∈ P, ¬(p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2)

/-- `v` is the endpoint of no pair of `P`. -/
private def Unp (P : Finset (ℕ × ℕ)) (v : ℕ) : Prop := ∀ p ∈ P, p.1 ≠ v ∧ p.2 ≠ v

/-- `v` lies strictly inside a pair of `P`. -/
private def Cov (P : Finset (ℕ × ℕ)) (v : ℕ) : Prop := ∃ p ∈ P, p.1 < v ∧ v < p.2

/-- The pair `p` crosses the pair `(i, j)`. -/
private def Crosses (p : ℕ × ℕ) (i j : ℕ) : Prop :=
  (p.1 < i ∧ i < p.2 ∧ p.2 < j) ∨ (i < p.1 ∧ p.1 < j ∧ j < p.2)

/-- No pair of free positions of `[lo, hi)` can be added to `P`. -/
private def Sat (lo hi : ℕ) (P : Finset (ℕ × ℕ)) : Prop :=
  ∀ i j, lo ≤ i → i + 1 < j → j < hi → Unp P i → Unp P j → ∃ p ∈ P, Crosses p i j

/-- Every free position of `[c, hi)` lies inside a pair of `P`. -/
private def CovFrom (c hi : ℕ) (P : Finset (ℕ × ℕ)) : Prop :=
  ∀ v, c ≤ v → v < hi → Unp P v → Cov P v

open Classical in
/-- Saturated stacks on `[lo, hi)` with `k` pairs whose free positions from `lo + r` on are
covered. -/
private noncomputable def Fam (lo hi k r : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (Finset.Ico lo hi ×ˢ Finset.Ico lo hi).powerset.filter fun P =>
    Stk lo hi P ∧ Sat lo hi P ∧ CovFrom (lo + r) hi P ∧ P.card = k

private theorem subset_of_stk {lo hi : ℕ} {P : Finset (ℕ × ℕ)} (h : Stk lo hi P) :
    P ⊆ Finset.Ico lo hi ×ˢ Finset.Ico lo hi := by
  intro p hp
  have := h.1 p hp
  simp only [Finset.mem_product, Finset.mem_Ico]
  omega

private theorem mem_fam {lo hi k r : ℕ} {P : Finset (ℕ × ℕ)} :
    P ∈ Fam lo hi k r ↔ Stk lo hi P ∧ Sat lo hi P ∧ CovFrom (lo + r) hi P ∧ P.card = k := by
  classical
  unfold Fam
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨subset_of_stk h.1, h⟩⟩

/-! ### Translation -/

/-- Shift a pair up by `t`. -/
private def sh (t : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.1 + t, p.2 + t)

/-- Shift a pair down by `t`. -/
private def unsh (t : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.1 - t, p.2 - t)

private theorem sh_injective (t : ℕ) : Function.Injective (sh t) := by
  intro p q h
  have e1 := congrArg Prod.fst h
  have e2 := congrArg Prod.snd h
  simp only [sh] at e1 e2
  exact Prod.ext (by omega) (by omega)

private theorem stk_shift_iff {lo hi t : ℕ} {P : Finset (ℕ × ℕ)} :
    Stk (lo + t) (hi + t) (P.image (sh t)) ↔ Stk lo hi P := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_, fun p hp q hq => ?_⟩
    · have := h1 _ (Finset.mem_image_of_mem _ hp)
      simp only [sh] at this
      omega
    · have hne : sh t p ≠ sh t q := fun e => hpq (sh_injective t e)
      have := h2 _ (Finset.mem_image_of_mem _ hp) _ (Finset.mem_image_of_mem _ hq) hne
      simp only [sh] at this
      omega
    · have := h3 _ (Finset.mem_image_of_mem _ hp) _ (Finset.mem_image_of_mem _ hq)
      simp only [sh] at this
      omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_, fun p hp q hq => ?_⟩
    · obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hp
      have := h1 p' hp'
      simp only [sh]
      omega
    · obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hq
      have hne : p' ≠ q' := fun e => hpq (e ▸ rfl)
      have := h2 p' hp' q' hq' hne
      simp only [sh]
      omega
    · obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hq
      have := h3 p' hp' q' hq'
      simp only [sh]
      omega

private theorem unp_shift_iff {t v : ℕ} {P : Finset (ℕ × ℕ)} :
    Unp (P.image (sh t)) (v + t) ↔ Unp P v := by
  constructor
  · intro h p hp
    have := h _ (Finset.mem_image_of_mem _ hp)
    simp only [sh] at this
    omega
  · intro h p hp
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hp
    have := h p' hp'
    simp only [sh]
    omega

private theorem cov_shift_iff {t v : ℕ} {P : Finset (ℕ × ℕ)} :
    Cov (P.image (sh t)) (v + t) ↔ Cov P v := by
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hp
    simp only [sh] at h
    exact ⟨p', hp', by omega⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨sh t p, Finset.mem_image_of_mem _ hp, by simp only [sh]; omega⟩

private theorem crosses_shift_iff {t i j : ℕ} {p : ℕ × ℕ} :
    Crosses (sh t p) (i + t) (j + t) ↔ Crosses p i j := by
  simp only [Crosses, sh]
  omega

private theorem sat_shift_iff {lo hi t : ℕ} {P : Finset (ℕ × ℕ)} :
    Sat (lo + t) (hi + t) (P.image (sh t)) ↔ Sat lo hi P := by
  constructor
  · intro h i j hi hij hj hui huj
    obtain ⟨p, hp, hc⟩ := h (i + t) (j + t) (by omega) (by omega) (by omega)
      (unp_shift_iff.2 hui) (unp_shift_iff.2 huj)
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hp
    exact ⟨p', hp', crosses_shift_iff.1 hc⟩
  · intro h i j hi hij hj hui huj
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + t := ⟨i - t, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + t := ⟨j - t, by omega⟩
    obtain ⟨p, hp, hc⟩ := h i' j' (by omega) (by omega) (by omega)
      (unp_shift_iff.1 hui) (unp_shift_iff.1 huj)
    exact ⟨sh t p, Finset.mem_image_of_mem _ hp, crosses_shift_iff.2 hc⟩

private theorem covFrom_shift_iff {c hi t : ℕ} {P : Finset (ℕ × ℕ)} :
    CovFrom (c + t) (hi + t) (P.image (sh t)) ↔ CovFrom c hi P := by
  constructor
  · intro h v hcv hv hu
    exact cov_shift_iff.1 (h (v + t) (by omega) (by omega) (unp_shift_iff.2 hu))
  · intro h v hcv hv hu
    obtain ⟨v', rfl⟩ : ∃ v', v = v' + t := ⟨v - t, by omega⟩
    exact cov_shift_iff.2 (h v' (by omega) (by omega) (unp_shift_iff.1 hu))

private theorem image_sh_unsh {t : ℕ} {Q : Finset (ℕ × ℕ)} (h : ∀ p ∈ Q, t ≤ p.1 ∧ t ≤ p.2) :
    (Q.image (unsh t)).image (sh t) = Q := by
  rw [Finset.image_image]
  conv_rhs => rw [← Finset.image_id (s := Q)]
  apply Finset.image_congr
  intro p hp
  have := h p hp
  simp only [Function.comp, sh, unsh, id]
  exact Prod.ext (by simp; omega) (by simp; omega)

private theorem image_unsh_sh (t : ℕ) (P : Finset (ℕ × ℕ)) :
    (P.image (sh t)).image (unsh t) = P := by
  rw [Finset.image_image]
  conv_rhs => rw [← Finset.image_id (s := P)]
  apply Finset.image_congr
  intro p _
  simp only [Function.comp, sh, unsh, id, Nat.add_sub_cancel]

private theorem card_fam_shift (lo hi k r t : ℕ) :
    (Fam (lo + t) (hi + t) k r).card = (Fam lo hi k r).card := by
  symm
  apply Finset.card_nbij' (fun P => P.image (sh t)) (fun Q => Q.image (unsh t))
  · intro P hP
    have hP' := mem_fam.1 hP
    refine mem_fam.2 ⟨stk_shift_iff.2 hP'.1, sat_shift_iff.2 hP'.2.1, ?_, ?_⟩
    · have := covFrom_shift_iff (t := t) |>.2 hP'.2.2.1
      rwa [show lo + r + t = lo + t + r by omega] at this
    · rw [Finset.card_image_of_injective _ (sh_injective t)]
      exact hP'.2.2.2
  · intro Q hQ
    have hQ' := mem_fam.1 hQ
    have hb : ∀ p ∈ Q, t ≤ p.1 ∧ t ≤ p.2 := fun p hp => by
      have := hQ'.1.1 p hp
      omega
    rw [← image_sh_unsh hb] at hQ'
    refine mem_fam.2 ⟨stk_shift_iff.1 hQ'.1, sat_shift_iff.1 hQ'.2.1, ?_, ?_⟩
    · have h := hQ'.2.2.1
      rw [show lo + t + r = lo + r + t by omega] at h
      exact covFrom_shift_iff.1 h
    · rw [← hQ'.2.2.2, Finset.card_image_of_injective _ (sh_injective t)]
  · intro P _
    exact image_unsh_sh t P
  · intro Q hQ
    have hQ' := mem_fam.1 hQ
    exact image_sh_unsh fun p hp => by
      have := hQ'.1.1 p hp
      omega

private instance (P : Finset (ℕ × ℕ)) (v : ℕ) : Decidable (Unp P v) :=
  inferInstanceAs (Decidable (∀ p ∈ P, p.1 ≠ v ∧ p.2 ≠ v))

/-! ### Decomposition at the first position -/

/-- The pairs strictly inside `(lo, j)`. -/
private def inner (lo j : ℕ) (P : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  P.filter fun p => lo < p.1 ∧ p.2 < j

/-- The pairs to the right of `j`. -/
private def outer (j : ℕ) (P : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  P.filter fun p => j < p.1

/-- The pair `(lo, j)` with `Q1` inside and `Q2` to its right. -/
private def glue (lo j : ℕ) (Q1 Q2 : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  insert (lo, j) (Q1 ∪ Q2)

private theorem elem_cases {lo hi j : ℕ} {P : Finset (ℕ × ℕ)} (hP : Stk lo hi P)
    (hj : (lo, j) ∈ P) {p : ℕ × ℕ} (hp : p ∈ P) :
    p = (lo, j) ∨ (lo < p.1 ∧ p.2 < j) ∨ j < p.1 := by
  by_cases hpe : p = (lo, j)
  · exact Or.inl hpe
  right
  have hd := hP.2.1 p hp (lo, j) hj hpe
  have hb := hP.1 p hp
  have hnc := hP.2.2 (lo, j) hj p hp
  simp only at hd hnc
  omega

private theorem unp_of_unp_inner {lo hi j v : ℕ} {P : Finset (ℕ × ℕ)} (hP : Stk lo hi P)
    (hj : (lo, j) ∈ P) (hv1 : lo < v) (hv2 : v < j) (h : Unp (inner lo j P) v) : Unp P v := by
  intro p hp
  rcases elem_cases hP hj hp with rfl | hin | hout
  · exact ⟨by simp only; omega, by simp only; omega⟩
  · exact h p (Finset.mem_filter.2 ⟨hp, hin⟩)
  · have := hP.1 p hp
    omega

private theorem unp_of_unp_outer {lo hi j v : ℕ} {P : Finset (ℕ × ℕ)} (hP : Stk lo hi P)
    (hj : (lo, j) ∈ P) (hv : j < v) (h : Unp (outer j P) v) : Unp P v := by
  intro p hp
  rcases elem_cases hP hj hp with rfl | hin | hout
  · have := hP.1 _ hj
    exact ⟨by simp only at this ⊢; omega, by simp only; omega⟩
  · have := hP.1 p hp
    omega
  · exact h p (Finset.mem_filter.2 ⟨hp, hout⟩)

private theorem eq_glue {lo hi j : ℕ} {P : Finset (ℕ × ℕ)} (hP : Stk lo hi P)
    (hj : (lo, j) ∈ P) : glue lo j (inner lo j P) (outer j P) = P := by
  ext p
  simp only [glue, inner, outer, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (rfl | ⟨hp, _⟩ | ⟨hp, _⟩)
    · exact hj
    · exact hp
    · exact hp
  · intro hp
    rcases elem_cases hP hj hp with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hp, h⟩)
    · exact Or.inr (Or.inr ⟨hp, h⟩)

private theorem card_decomp {lo hi j : ℕ} {P : Finset (ℕ × ℕ)} (hP : Stk lo hi P)
    (hj : (lo, j) ∈ P) : (inner lo j P).card + (outer j P).card + 1 = P.card := by
  have hjb := hP.1 _ hj
  simp only at hjb
  conv_rhs => rw [← eq_glue hP hj]
  have hdisj : Disjoint (inner lo j P) (outer j P) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [inner, outer, Finset.mem_filter] at h1 h2
    have := hP.1 p h1.1
    omega
  have hnot : (lo, j) ∉ inner lo j P ∪ outer j P := by
    intro h
    rw [Finset.mem_union] at h
    rcases h with h | h
    · obtain ⟨-, h⟩ := Finset.mem_filter.1 h
      simp only at h
      omega
    · obtain ⟨-, h⟩ := Finset.mem_filter.1 h
      simp only at h
      omega
  rw [glue, Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj]

private theorem inner_mem {lo hi j k r : ℕ} {P : Finset (ℕ × ℕ)} (hP : P ∈ Fam lo hi k r)
    (hj : (lo, j) ∈ P) :
    inner lo j P ∈ Fam (lo + 1) j (inner lo j P).card (j - lo - 1) := by
  obtain ⟨hS, hSat, -, -⟩ := mem_fam.1 hP
  have hjb := hS.1 _ hj
  simp only at hjb
  refine mem_fam.2 ⟨⟨?_, ?_, ?_⟩, ?_, ?_, rfl⟩
  · intro p hp
    rw [inner, Finset.mem_filter] at hp
    have := hS.1 p hp.1
    omega
  · intro p hp q hq hpq
    exact hS.2.1 p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1 hpq
  · intro p hp q hq
    exact hS.2.2 p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1
  · intro i i' hi hii hi' hu hu'
    obtain ⟨p, hp, hc⟩ := hSat i i' (by omega) hii (by omega)
      (unp_of_unp_inner hS hj (by omega) (by omega) hu)
      (unp_of_unp_inner hS hj (by omega) (by omega) hu')
    refine ⟨p, Finset.mem_filter.2 ⟨hp, ?_⟩, hc⟩
    rcases elem_cases hS hj hp with rfl | h | h
    · simp only [Crosses] at hc
      omega
    · exact h
    · simp only [Crosses] at hc
      have := hS.1 p hp
      omega
  · intro v hv1 hv2
    omega

private theorem outer_mem {lo hi j k r : ℕ} {P : Finset (ℕ × ℕ)} (hP : P ∈ Fam lo hi k r)
    (hj : (lo, j) ∈ P) :
    outer j P ∈ Fam (j + 1) hi (outer j P).card (r - (j + 1 - lo)) := by
  obtain ⟨hS, hSat, hCov, -⟩ := mem_fam.1 hP
  have hjb := hS.1 _ hj
  simp only at hjb
  refine mem_fam.2 ⟨⟨?_, ?_, ?_⟩, ?_, ?_, rfl⟩
  · intro p hp
    rw [outer, Finset.mem_filter] at hp
    have := hS.1 p hp.1
    omega
  · intro p hp q hq hpq
    exact hS.2.1 p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1 hpq
  · intro p hp q hq
    exact hS.2.2 p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1
  · intro i i' hi hii hi' hu hu'
    obtain ⟨p, hp, hc⟩ := hSat i i' (by omega) hii hi'
      (unp_of_unp_outer hS hj (by omega) hu) (unp_of_unp_outer hS hj (by omega) hu')
    refine ⟨p, Finset.mem_filter.2 ⟨hp, ?_⟩, hc⟩
    rcases elem_cases hS hj hp with rfl | h | h
    · simp only [Crosses] at hc
      omega
    · simp only [Crosses] at hc
      have := hS.1 p hp
      omega
    · exact h
  · intro v hv1 hv2 hu
    obtain ⟨p, hp, hpv⟩ := hCov v (by omega) hv2 (unp_of_unp_outer hS hj (by omega) hu)
    refine ⟨p, Finset.mem_filter.2 ⟨hp, ?_⟩, hpv⟩
    rcases elem_cases hS hj hp with rfl | h | h
    · simp only at hpv
      omega
    · omega
    · exact h

private theorem glue_mem {lo hi j k1 k2 r : ℕ} {Q1 Q2 : Finset (ℕ × ℕ)} (hj1 : lo + 2 ≤ j)
    (hj2 : j < hi) (h1 : Q1 ∈ Fam (lo + 1) j k1 (j - lo - 1))
    (h2 : Q2 ∈ Fam (j + 1) hi k2 (r - (j + 1 - lo))) :
    glue lo j Q1 Q2 ∈ Fam lo hi (k1 + k2 + 1) r := by
  obtain ⟨hS1, hSat1, -, hc1⟩ := mem_fam.1 h1
  obtain ⟨hS2, hSat2, hCov2, hc2⟩ := mem_fam.1 h2
  have hcases : ∀ p ∈ glue lo j Q1 Q2, (p = (lo, j) ∧ p.1 = lo ∧ p.2 = j) ∨
      (p ∈ Q1 ∧ lo + 1 ≤ p.1 ∧ p.1 + 1 < p.2 ∧ p.2 < j) ∨
      (p ∈ Q2 ∧ j + 1 ≤ p.1 ∧ p.1 + 1 < p.2 ∧ p.2 < hi) := by
    intro p hp
    rw [glue, Finset.mem_insert, Finset.mem_union] at hp
    rcases hp with h | h | h
    · exact Or.inl ⟨h, by rw [h], by rw [h]⟩
    · exact Or.inr (Or.inl ⟨h, hS1.1 p h⟩)
    · exact Or.inr (Or.inr ⟨h, hS2.1 p h⟩)
  have hmem1 : ∀ p ∈ Q1, p ∈ glue lo j Q1 Q2 := fun p hp => by
    simp only [glue, Finset.mem_insert, Finset.mem_union, hp, true_or, or_true]
  have hmem2 : ∀ p ∈ Q2, p ∈ glue lo j Q1 Q2 := fun p hp => by
    simp only [glue, Finset.mem_insert, Finset.mem_union, hp, or_true]
  have hlj : (lo, j) ∈ glue lo j Q1 Q2 := by
    simp only [glue, Finset.mem_insert, true_or]
  have hunp : ∀ v, Unp (glue lo j Q1 Q2) v → Unp Q1 v ∧ Unp Q2 v ∧ v ≠ lo ∧ v ≠ j := by
    intro v hv
    refine ⟨fun p hp => hv p (hmem1 p hp), fun p hp => hv p (hmem2 p hp), ?_, ?_⟩
    · exact fun e => (hv _ hlj).1 e.symm
    · exact fun e => (hv _ hlj).2 e.symm
  refine mem_fam.2 ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro p hp
    rcases hcases p hp with ⟨-, h, h'⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  · intro p hp q hq hpq
    rcases hcases p hp with ⟨hp0, h⟩ | ⟨hp1, h⟩ | ⟨hp2, h⟩ <;>
      rcases hcases q hq with ⟨hq0, h'⟩ | ⟨hq1, h'⟩ | ⟨hq2, h'⟩
    · exact absurd (hp0.trans hq0.symm) hpq
    all_goals first
      | exact hS1.2.1 p hp1 q hq1 hpq
      | exact hS2.2.1 p hp2 q hq2 hpq
      | omega
  · intro p hp q hq
    rcases hcases p hp with ⟨hp0, h⟩ | ⟨hp1, h⟩ | ⟨hp2, h⟩ <;>
      rcases hcases q hq with ⟨hq0, h'⟩ | ⟨hq1, h'⟩ | ⟨hq2, h'⟩
    all_goals first
      | exact hS1.2.2 p hp1 q hq1
      | exact hS2.2.2 p hp2 q hq2
      | omega
  · intro i i' hi hii hi' hu hu'
    obtain ⟨hu1, hu2, hil, hij⟩ := hunp i hu
    obtain ⟨hu1', hu2', hil', hij'⟩ := hunp i' hu'
    rcases Nat.lt_or_gt_of_ne hij with hij | hij
    · rcases Nat.lt_or_gt_of_ne hij' with hij' | hij'
      · obtain ⟨p, hp, hc⟩ := hSat1 i i' (by omega) hii hij' hu1 hu1'
        exact ⟨p, hmem1 p hp, hc⟩
      · exact ⟨(lo, j), hlj, Or.inl ⟨show lo < i by omega, show i < j by omega,
          show j < i' by omega⟩⟩
    · obtain ⟨p, hp, hc⟩ := hSat2 i i' (by omega) hii hi' hu2 hu2'
      exact ⟨p, hmem2 p hp, hc⟩
  · intro v hv1 hv2 hu
    obtain ⟨-, hu2, hvl, hvj⟩ := hunp v hu
    rcases Nat.lt_or_gt_of_ne hvj with hvj | hvj
    · exact ⟨(lo, j), hlj, show lo < v by omega, show v < j by omega⟩
    · obtain ⟨p, hp, hpv⟩ := hCov2 v (by omega) hv2 hu2
      exact ⟨p, hmem2 p hp, hpv⟩
  · have hnot : (lo, j) ∉ Q1 ∪ Q2 := by
      rw [Finset.mem_union]
      rintro (h | h)
      · have := hS1.1 _ h
        simp only at this
        omega
      · have := hS2.1 _ h
        simp only at this
        omega
    have hdisj : Disjoint Q1 Q2 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have := hS1.1 p hp1
      have := hS2.1 p hp2
      omega
    rw [glue, Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj, hc1, hc2]

private theorem inner_glue {lo hi j k1 k2 r : ℕ} {Q1 Q2 : Finset (ℕ × ℕ)}
    (h1 : Q1 ∈ Fam (lo + 1) j k1 (j - lo - 1)) (h2 : Q2 ∈ Fam (j + 1) hi k2 r) :
    inner lo j (glue lo j Q1 Q2) = Q1 := by
  ext p
  simp only [inner, glue, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
  constructor
  · rintro ⟨rfl | h | h, h'⟩
    · simp at h'
    · exact h
    · have := (mem_fam.1 h2).1.1 p h
      omega
  · intro h
    have := (mem_fam.1 h1).1.1 p h
    exact ⟨Or.inr (Or.inl h), by omega, by omega⟩

private theorem outer_glue {lo hi j k1 k2 r : ℕ} {Q1 Q2 : Finset (ℕ × ℕ)} (hj : lo < j)
    (h1 : Q1 ∈ Fam (lo + 1) j k1 (j - lo - 1)) (h2 : Q2 ∈ Fam (j + 1) hi k2 r) :
    outer j (glue lo j Q1 Q2) = Q2 := by
  ext p
  simp only [outer, glue, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
  constructor
  · rintro ⟨rfl | h | h, h'⟩
    · simp only at h'
      omega
    · have := (mem_fam.1 h1).1.1 p h
      omega
    · exact h
  · intro h
    have := (mem_fam.1 h2).1.1 p h
    exact ⟨Or.inr (Or.inr h), by omega⟩

private theorem card_paired (lo hi j k r : ℕ) (hj1 : lo + 2 ≤ j) (hj2 : j < hi) :
    ((Fam lo hi (k + 1) r).filter fun P => (lo, j) ∈ P).card =
      ∑ kk ∈ Finset.antidiagonal k,
        (Fam (lo + 1) j kk.1 (j - lo - 1)).card *
          (Fam (j + 1) hi kk.2 (r - (j + 1 - lo))).card := by
  have hsig : ∑ kk ∈ Finset.antidiagonal k,
      (Fam (lo + 1) j kk.1 (j - lo - 1)).card * (Fam (j + 1) hi kk.2 (r - (j + 1 - lo))).card =
      ((Finset.antidiagonal k).sigma fun kk =>
        Fam (lo + 1) j kk.1 (j - lo - 1) ×ˢ Fam (j + 1) hi kk.2 (r - (j + 1 - lo))).card := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun kk _ => (Finset.card_product _ _).symm
  rw [hsig]
  apply Finset.card_nbij'
    (fun P => (⟨((inner lo j P).card, (outer j P).card), (inner lo j P, outer j P)⟩ :
      (_ : ℕ × ℕ) × (Finset (ℕ × ℕ) × Finset (ℕ × ℕ))))
    (fun x => glue lo j x.2.1 x.2.2)
  · intro P hP
    have hP' := Finset.mem_filter.1 (Finset.mem_coe.1 hP)
    have hS := (mem_fam.1 hP'.1).1
    have hcard := (mem_fam.1 hP'.1).2.2.2
    have hd := card_decomp hS hP'.2
    refine Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨Finset.mem_antidiagonal.2 ?_,
      Finset.mem_product.2 ⟨inner_mem hP'.1 hP'.2, outer_mem hP'.1 hP'.2⟩⟩)
    change (inner lo j P).card + (outer j P).card = k
    omega
  · rintro ⟨⟨k1, k2⟩, Q1, Q2⟩ hx
    have hx' := Finset.mem_sigma.1 (Finset.mem_coe.1 hx)
    rw [Finset.mem_product, Finset.mem_antidiagonal] at hx'
    have hg := glue_mem hj1 hj2 hx'.2.1 hx'.2.2
    rw [hx'.1] at hg
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hg, ?_⟩)
    simp only [glue, Finset.mem_insert, true_or]
  · intro P hP
    have hP' := Finset.mem_filter.1 (Finset.mem_coe.1 hP)
    exact eq_glue (mem_fam.1 hP'.1).1 hP'.2
  · rintro ⟨⟨k1, k2⟩, Q1, Q2⟩ hx
    have hx' := Finset.mem_sigma.1 (Finset.mem_coe.1 hx)
    rw [Finset.mem_product] at hx'
    simp only
    rw [inner_glue hx'.2.1 hx'.2.2, outer_glue (by omega) hx'.2.1 hx'.2.2,
      (mem_fam.1 hx'.2.1).2.2.2, (mem_fam.1 hx'.2.2).2.2.2]

private theorem card_paired_zero (lo hi j r : ℕ) :
    ((Fam lo hi 0 r).filter fun P => (lo, j) ∈ P).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro P hP hlj
  have := (mem_fam.1 hP).2.2.2
  rw [Finset.card_eq_zero] at this
  rw [this] at hlj
  exact Finset.notMem_empty _ hlj

private theorem filter_unp_eq (lo hi k r : ℕ) (hr : r ≠ 0) :
    ((Fam lo hi k r).filter fun P => Unp P lo) = Fam (lo + 1) hi k (min r 2 - 1) := by
  ext P
  rw [Finset.mem_filter, mem_fam, mem_fam]
  constructor
  · rintro ⟨⟨hS, hSat, hCov, hc⟩, hu⟩
    refine ⟨⟨fun p hp => ?_, hS.2.1, hS.2.2⟩,
      fun i j hi hij hj hui huj => hSat i j (by omega) hij hj hui huj, ?_, hc⟩
    · have := hS.1 p hp
      have := hu p hp
      omega
    · intro v hv1 hv2 hv
      by_cases hr1 : r = 1
      · exact hCov v (by omega) hv2 hv
      · obtain ⟨p, hp, hc⟩ := hSat lo v le_rfl (by omega) hv2 hu hv
        refine ⟨p, hp, ?_⟩
        have := hS.1 p hp
        simp only [Crosses] at hc
        omega
  · rintro ⟨hS, hSat, hCov, hc⟩
    have hu : Unp P lo := fun p hp => by
      have := hS.1 p hp
      omega
    refine ⟨⟨⟨fun p hp => ?_, hS.2.1, hS.2.2⟩, ?_, ?_, hc⟩, hu⟩
    · have := hS.1 p hp
      omega
    · intro i j hi hij hj hui huj
      by_cases hil : i = lo
      · obtain ⟨p, hp, hpj⟩ := hCov j (by omega) hj huj
        have := hS.1 p hp
        exact ⟨p, hp, Or.inr ⟨by omega, hpj.1, hpj.2⟩⟩
      · exact hSat i j (by omega) hij hj hui huj
    · intro v hv1 hv2 hv
      exact hCov v (by omega) hv2 hv

private theorem filter_unp_eq_zero (lo hi k : ℕ) (h : lo < hi) :
    ((Fam lo hi k 0).filter fun P => Unp P lo) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro P hP hu
  obtain ⟨hS, -, hCov, -⟩ := mem_fam.1 hP
  obtain ⟨p, hp, hpl⟩ := hCov lo (by omega) h hu
  have := hS.1 p hp
  omega

private theorem filter_not_unp_eq (lo hi k r : ℕ) :
    ((Fam lo hi k r).filter fun P => ¬ Unp P lo) =
      (Finset.Ico (lo + 2) hi).biUnion fun j => (Fam lo hi k r).filter fun P => (lo, j) ∈ P := by
  ext P
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ico]
  constructor
  · rintro ⟨hP, hu⟩
    obtain ⟨hS, -⟩ := mem_fam.1 hP
    have hex : ∃ p ∈ P, p.1 = lo ∨ p.2 = lo := by
      by_contra hne
      apply hu
      intro p hp
      exact ⟨fun e => hne ⟨p, hp, Or.inl e⟩, fun e => hne ⟨p, hp, Or.inr e⟩⟩
    obtain ⟨p, hp, h⟩ := hex
    have hb := hS.1 p hp
    have hp1 : p.1 = lo := by omega
    refine ⟨p.2, by omega, hP, ?_⟩
    have hpe : p = (lo, p.2) := Prod.ext hp1 rfl
    rwa [← hpe]
  · rintro ⟨j, -, hP, hlj⟩
    exact ⟨hP, fun hu => (hu _ hlj).1 rfl⟩

private theorem pairwiseDisjoint_paired (lo hi k r : ℕ) :
    (↑(Finset.Ico (lo + 2) hi) : Set ℕ).PairwiseDisjoint
      fun j => (Fam lo hi k r).filter fun P => (lo, j) ∈ P := by
  intro j _ j' _ hjj'
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro P hP hP'
  rw [Finset.mem_filter] at hP hP'
  have hS := (mem_fam.1 hP.1).1
  by_cases h : (lo, j) = (lo, j')
  · exact hjj' (congrArg Prod.snd h)
  · have := hS.2.1 _ hP.2 _ hP'.2 h
    simp at this

private theorem card_fam_eq (lo hi k r : ℕ) (h : lo < hi) :
    (Fam lo hi k r).card =
      (if r = 0 then 0 else (Fam (lo + 1) hi k (min r 2 - 1)).card) +
        ∑ j ∈ Finset.Ico (lo + 2) hi, ((Fam lo hi k r).filter fun P => (lo, j) ∈ P).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := Fam lo hi k r) (fun P => Unp P lo),
    filter_not_unp_eq, Finset.card_biUnion (pairwiseDisjoint_paired lo hi k r)]
  congr 1
  split_ifs with hr
  · subst hr
    rw [filter_unp_eq_zero lo hi k h]
    rfl
  · rw [filter_unp_eq lo hi k r hr]

/-! ### Counts by length -/

/-- The number of saturated stacks on `[0, L)` with `k` pairs whose free positions from `r` on
are covered. -/
private noncomputable def cnt (L k r : ℕ) : ℕ := (Fam 0 L k r).card

private theorem card_fam_eq_cnt (lo hi k r : ℕ) (h : lo ≤ hi) :
    (Fam lo hi k r).card = cnt (hi - lo) k r := by
  have := card_fam_shift 0 (hi - lo) k r lo
  rw [show 0 + lo = lo by omega, show hi - lo + lo = hi by omega] at this
  exact this

private theorem cnt_vacuous (L k r : ℕ) (hr : L ≤ r) : cnt L k r = cnt L k L := by
  have hfam : Fam 0 L k r = Fam 0 L k L := by
    ext P
    rw [mem_fam, mem_fam]
    have h1 : CovFrom (0 + r) L P := fun v hv1 hv2 => absurd hv2 (by omega)
    have h2 : CovFrom (0 + L) L P := fun v hv1 hv2 => absurd hv2 (by omega)
    exact ⟨fun h => ⟨h.1, h.2.1, h2, h.2.2.2⟩, fun h => ⟨h.1, h.2.1, h1, h.2.2.2⟩⟩
  unfold cnt
  rw [hfam]

/-- Splitting at the partner of the first position: the inner part of length `j - 1` and the
outer part of length `L - 1 - j`. -/
private def conv (f g : ℕ → ℕ → ℕ) (L k : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico 2 L,
    if k = 0 then 0 else ∑ kk ∈ Finset.antidiagonal (k - 1), f (j - 1) kk.1 * g (L - 1 - j) kk.2

private theorem cnt_succ (L k r : ℕ) :
    cnt (L + 1) k r = (if r = 0 then 0 else cnt L k (min r 2 - 1)) +
      ∑ j ∈ Finset.Ico 2 (L + 1),
        if k = 0 then 0 else ∑ kk ∈ Finset.antidiagonal (k - 1),
          cnt (j - 1) kk.1 (j - 1) * cnt (L - j) kk.2 (r - (j + 1)) := by
  rw [cnt, card_fam_eq 0 (L + 1) k r (by omega)]
  congr 1
  · split_ifs with hr
    · rfl
    · rw [card_fam_eq_cnt (0 + 1) (L + 1) k _ (by omega), show L + 1 - (0 + 1) = L by omega]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Ico] at hj
    rcases k with _ | k
    · rw [card_paired_zero, ite_eq_left rfl]
    · rw [card_paired 0 (L + 1) j k r (by omega) (by omega), ite_eq_right (by omega),
        show k + 1 - 1 = k by omega]
      apply Finset.sum_congr rfl
      intro kk _
      rw [card_fam_eq_cnt (0 + 1) j kk.1 (j - 0 - 1) (by omega),
        card_fam_eq_cnt (j + 1) (L + 1) kk.2 (r - (j + 1 - 0)) (by omega),
        show j - (0 + 1) = j - 1 by omega, show j - 0 - 1 = j - 1 by omega,
        show L + 1 - (j + 1) = L - j by omega, show r - (j + 1 - 0) = r - (j + 1) by omega]

/-- Saturated stacks on `[0, L)` with `k` pairs. -/
private noncomputable def fa (L k : ℕ) : ℕ := cnt L k L

/-- Saturated stacks on `[0, L)` with `k` pairs whose free positions other than `0` are
covered. -/
private noncomputable def fb (L k : ℕ) : ℕ := cnt L k 1

/-- Saturated stacks on `[0, L)` with `k` pairs whose free positions are all covered. -/
private noncomputable def fd (L k : ℕ) : ℕ := cnt L k 0

private theorem fa_succ (L k : ℕ) : fa (L + 1) k = fb L k + conv fa fa (L + 1) k := by
  unfold fa fb conv
  rw [cnt_succ, ite_eq_right (by omega)]
  congr 1
  · rcases Nat.eq_zero_or_pos L with rfl | hL
    · rw [cnt_vacuous 0 k _ (by omega), cnt_vacuous 0 k 1 (by omega)]
    · rw [show min (L + 1) 2 - 1 = 1 by omega]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Ico] at hj
    split_ifs
    · rfl
    · apply Finset.sum_congr rfl
      intro kk _
      rw [show L + 1 - 1 - j = L - j by omega, show L + 1 - (j + 1) = L - j by omega]

private theorem fb_succ (L k : ℕ) : fb (L + 1) k = fd L k + conv fa fd (L + 1) k := by
  unfold fa fb fd conv
  rw [cnt_succ, ite_eq_right (by omega), show min 1 2 - 1 = 0 by omega]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_Ico] at hj
  split_ifs
  · rfl
  · apply Finset.sum_congr rfl
    intro kk _
    rw [show L + 1 - 1 - j = L - j by omega, show 1 - (j + 1) = 0 by omega]

private theorem fd_succ (L k : ℕ) : fd (L + 1) k = conv fa fd (L + 1) k := by
  unfold fa fd conv
  rw [cnt_succ, ite_eq_left rfl, zero_add]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_Ico] at hj
  split_ifs
  · rfl
  · apply Finset.sum_congr rfl
    intro kk _
    rw [show L + 1 - 1 - j = L - j by omega, show 0 - (j + 1) = 0 by omega]

private theorem cnt_zero (k r : ℕ) : cnt 0 k r = if k = 0 then 1 else 0 := by
  have hfam : Fam 0 0 k r = if k = 0 then {∅} else ∅ := by
    ext P
    rw [mem_fam]
    constructor
    · rintro ⟨hS, -, -, hc⟩
      have hP : P = ∅ := Finset.eq_empty_of_forall_notMem fun p hp => by
        have := hS.1 p hp
        omega
      subst hP
      rw [Finset.card_empty] at hc
      subst hc
      simp
    · intro h
      split_ifs at h with hk
      · rw [Finset.mem_singleton] at h
        subst h
        refine ⟨⟨by simp, by simp, by simp⟩, fun i j _ _ hj => absurd hj (by omega),
          fun v _ hv => absurd hv (by omega), by simp [hk]⟩
      · simp at h
  unfold cnt
  rw [hfam]
  split_ifs <;> simp

private theorem stk_iff_isStructure (L : ℕ) (P : Finset (ℕ × ℕ)) :
    Stk 0 L P ↔ IsStructure (fun _ _ : Unit => True) (2 - 1) (List.replicate L ()) P := by
  rw [isStructure_unit_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun p hp => by have := h1 p hp; omega, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun p hp => by have := h1 p hp; omega, h2, h3⟩

private theorem cnt_eq_zero (L k r : ℕ) (h : L < 2 * k) : cnt L k r = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro P hP
  obtain ⟨hS, -, -, hc⟩ := mem_fam.1 hP
  have hne : P.Nonempty := by
    rw [← Finset.card_pos]
    omega
  have := card_le_of_isStructure ((stk_iff_isStructure L P).1 hS) hne
  omega

private theorem sat_iff (n : ℕ) (P : Finset (ℕ × ℕ)) (hS : Stk 0 n P) :
    (∀ a ∈ Finset.range n ×ˢ Finset.range n, a ∉ P →
      ¬ IsStructure (fun _ _ : Unit => True) (2 - 1) (List.replicate n ()) (insert a P)) ↔
      Sat 0 n P := by
  constructor
  · intro h i j _ hij hj hui huj
    have ha : (i, j) ∉ P := fun hm => (hui _ hm).1 rfl
    have hna := h (i, j) (by simp only [Finset.mem_product, Finset.mem_range]; omega) ha
    by_contra hno
    apply hna
    rw [← stk_iff_isStructure]
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rw [Finset.mem_insert] at hp
      rcases hp with rfl | hp
      · exact ⟨Nat.zero_le _, hij, hj⟩
      · exact hS.1 p hp
    · intro p hp q hq hpq
      rw [Finset.mem_insert] at hp hq
      rcases hp with rfl | hp <;> rcases hq with rfl | hq
      · exact absurd rfl hpq
      · have := hui q hq
        have := huj q hq
        exact ⟨fun e => (hui q hq).1 e.symm, fun e => (hui q hq).2 e.symm,
          fun e => (huj q hq).1 e.symm, fun e => (huj q hq).2 e.symm⟩
      · exact ⟨(hui p hp).1, (huj p hp).1, (hui p hp).2, (huj p hp).2⟩
      · exact hS.2.1 p hp q hq hpq
    · intro p hp q hq
      rw [Finset.mem_insert] at hp hq
      rcases hp with rfl | hp <;> rcases hq with rfl | hq
      · simp
      · exact fun hc => hno ⟨q, hq, Or.inr hc⟩
      · exact fun hc => hno ⟨p, hp, Or.inl hc⟩
      · exact hS.2.2 p hp q hq
  · intro h a _ haP hins
    rw [← stk_iff_isStructure] at hins
    obtain ⟨i, j⟩ := a
    have hb := hins.1 (i, j) (Finset.mem_insert_self _ _)
    simp only at hb
    have hu : ∀ p ∈ P, p.1 ≠ i ∧ p.1 ≠ j ∧ p.2 ≠ i ∧ p.2 ≠ j := fun p hp => by
      have hne : p ≠ (i, j) := fun e => haP (e ▸ hp)
      exact hins.2.1 p (Finset.mem_insert_of_mem hp) (i, j) (Finset.mem_insert_self _ _) hne
    obtain ⟨p, hp, hc⟩ := h i j (Nat.zero_le _) hb.2.1 hb.2.2
      (fun q hq => ⟨(hu q hq).1, (hu q hq).2.2.1⟩) (fun q hq => ⟨(hu q hq).2.1, (hu q hq).2.2.2⟩)
    rcases hc with hc | hc
    · exact hins.2.2 p (Finset.mem_insert_of_mem hp) (i, j) (Finset.mem_insert_self _ _) hc
    · exact hins.2.2 (i, j) (Finset.mem_insert_self _ _) p (Finset.mem_insert_of_mem hp) hc

private theorem kSaturatedCount_one_eq (n K : ℕ) (hK : maxArcs 2 n = K + 1) :
    kSaturatedCount 1 n = fa n K := by
  unfold kSaturatedCount fa cnt
  rw [hK]
  congr 1
  ext P
  rw [Finset.mem_filter, mem_structures, mem_fam]
  constructor
  · rintro ⟨hst, hsat, hc⟩
    have hS := (stk_iff_isStructure n P).2 hst
    exact ⟨hS, (sat_iff n P hS).1 hsat, fun v _ hv => absurd hv (by omega), by omega⟩
  · rintro ⟨hS, hsat, -, hc⟩
    exact ⟨(stk_iff_isStructure n P).1 hS, (sat_iff n P hS).2 hsat, by omega⟩

/-! ### Generating series by the number of free positions -/

open PowerSeries

/-- The row `K ↦ f (2K + u) K` of a count indexed by length and number of pairs: the structures
with `u` free positions, as a power series in the number of pairs. -/
private noncomputable def row (f : ℕ → ℕ → ℕ) (u : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun K => (f (2 * K + u) K : ℚ)

/-- No stack with `k` pairs fits on fewer than `2k` positions. -/
private def Vanish (f : ℕ → ℕ → ℕ) : Prop := ∀ m k, m < 2 * k → f m k = 0

private theorem sum_antidiagonal_shift (F : ℕ → ℕ → ℚ) (a b u : ℕ)
    (hF : ∀ m1 m2, (m1 < a ∨ m2 < b) → F m1 m2 = 0) :
    ∑ x ∈ Finset.antidiagonal (a + b + u), F x.1 x.2 =
      ∑ y ∈ Finset.antidiagonal u, F (a + y.1) (b + y.2) := by
  have hinj : Function.Injective (fun y : ℕ × ℕ => (a + y.1, b + y.2)) := by
    intro y y' h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  have himg : ∑ x ∈ (Finset.antidiagonal u).image (fun y : ℕ × ℕ => (a + y.1, b + y.2)),
      F x.1 x.2 = ∑ y ∈ Finset.antidiagonal u, F (a + y.1) (b + y.2) := by
    rw [Finset.sum_image (fun y _ y' _ h => hinj h)]
  rw [← himg]
  symm
  apply Finset.sum_subset
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [Finset.mem_antidiagonal] at hy ⊢
    omega
  · intro x hx hnx
    rw [Finset.mem_antidiagonal] at hx
    apply hF
    by_contra hc
    apply hnx
    rw [Finset.mem_image]
    refine ⟨(x.1 - a, x.2 - b), ?_, Prod.ext (show a + (x.1 - a) = x.1 by omega)
      (show b + (x.2 - b) = x.2 by omega)⟩
    rw [Finset.mem_antidiagonal]
    omega

private theorem sum_Ico_two (F : ℕ → ℕ → ℚ) (M : ℕ) :
    ∑ j ∈ Finset.Ico 2 (M + 2), F (j - 1) (M + 1 - j) =
      ∑ x ∈ Finset.antidiagonal M, F x.1 x.2 - F 0 M := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ F M, Finset.sum_range_succ',
    Finset.sum_Ico_eq_sum_range, show M + 2 - 2 = M by omega, Nat.sub_zero, add_sub_cancel_right]
  apply Finset.sum_congr rfl
  intro i _
  rw [show 2 + i - 1 = i + 1 by omega, show M + 1 - (2 + i) = M - (i + 1) by omega]

private theorem sum_antidiagonal_zero_left (f g : ℕ → ℕ → ℕ) (hf : Vanish f) (M K : ℕ) :
    ∑ kk ∈ Finset.antidiagonal K, (f 0 kk.1 : ℚ) * (g M kk.2 : ℚ) = (f 0 0 : ℚ) * g M K := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (f 0 i : ℚ) * (g M j : ℚ)) K,
    Finset.sum_range_succ', Nat.sub_zero]
  rw [Finset.sum_eq_zero, zero_add]
  intro i _
  rw [hf 0 (i + 1) (by omega), Nat.cast_zero, zero_mul]

private theorem row_conv (f g : ℕ → ℕ → ℕ) (hf : Vanish f) (hg : Vanish g) (u : ℕ) :
    PowerSeries.mk (fun K => (conv f g (2 * K + u) K : ℚ)) =
      X * (∑ p ∈ Finset.antidiagonal u, row f p.1 * row g p.2 - C (f 0 0 : ℚ) * row g u) := by
  ext K
  rw [coeff_mk]
  rcases K with _ | K
  · simp [conv]
  · rw [coeff_succ_X_mul, map_sub, map_sum, coeff_C_mul]
    simp only [coeff_mul, row, coeff_mk]
    set M := 2 * K + u with hM
    have hL : 2 * (K + 1) + u = M + 2 := by omega
    have step1 : (conv f g (M + 2) (K + 1) : ℚ) =
        ∑ kk ∈ Finset.antidiagonal K, ∑ j ∈ Finset.Ico 2 (M + 2),
          (f (j - 1) kk.1 : ℚ) * (g (M + 1 - j) kk.2 : ℚ) := by
      unfold conv
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      push_cast
      rw [Finset.sum_comm]
    rw [hL, step1]
    have step2 : ∀ kk ∈ Finset.antidiagonal K, ∑ j ∈ Finset.Ico 2 (M + 2),
          (f (j - 1) kk.1 : ℚ) * (g (M + 1 - j) kk.2 : ℚ) =
        ∑ y ∈ Finset.antidiagonal u, (f (2 * kk.1 + y.1) kk.1 : ℚ) * (g (2 * kk.2 + y.2) kk.2 : ℚ)
          - (f 0 kk.1 : ℚ) * (g M kk.2 : ℚ) := by
      intro kk hkk
      rw [Finset.mem_antidiagonal] at hkk
      rw [sum_Ico_two (fun m1 m2 => (f m1 kk.1 : ℚ) * (g m2 kk.2 : ℚ)) M]
      congr 1
      rw [show M = 2 * kk.1 + 2 * kk.2 + u by omega]
      refine sum_antidiagonal_shift (fun m1 m2 => (f m1 kk.1 : ℚ) * (g m2 kk.2 : ℚ))
        (2 * kk.1) (2 * kk.2) u ?_
      intro m1 m2 hm
      rcases hm with hm | hm
      · rw [hf m1 kk.1 hm, Nat.cast_zero, zero_mul]
      · rw [hg m2 kk.2 hm, Nat.cast_zero, mul_zero]
    rw [Finset.sum_congr rfl step2, Finset.sum_sub_distrib, sum_antidiagonal_zero_left f g hf,
      Finset.sum_comm]

private theorem vanish_fa : Vanish fa := fun m k h => cnt_eq_zero m k m h

private theorem vanish_fb : Vanish fb := fun m k h => cnt_eq_zero m k 1 h

private theorem vanish_fd : Vanish fd := fun m k h => cnt_eq_zero m k 0 h

private theorem fa_zero_zero : fa 0 0 = 1 := by
  unfold fa
  rw [cnt_zero, ite_eq_left rfl]

private theorem fd_zero_zero : fd 0 0 = 1 := by
  unfold fd
  rw [cnt_zero, ite_eq_left rfl]

private theorem fb_zero_zero : fb 0 0 = 1 := by
  unfold fb
  rw [cnt_zero, ite_eq_left rfl]

private theorem row_fa_succ (u : ℕ) :
    row fa (u + 1) = row fb u +
      X * (∑ p ∈ Finset.antidiagonal (u + 1), row fa p.1 * row fa p.2 - row fa (u + 1)) := by
  have h := row_conv fa fa vanish_fa vanish_fa (u + 1)
  rw [fa_zero_zero, Nat.cast_one, map_one, one_mul] at h
  rw [← h]
  ext K
  simp only [row, coeff_mk, map_add]
  rw [show 2 * K + (u + 1) = (2 * K + u) + 1 by ring, fa_succ, Nat.cast_add]

private theorem row_fa_zero :
    row fa 0 = 1 + X * (∑ p ∈ Finset.antidiagonal 0, row fa p.1 * row fa p.2 - row fa 0) := by
  have h := row_conv fa fa vanish_fa vanish_fa 0
  rw [fa_zero_zero, Nat.cast_one, map_one, one_mul] at h
  rw [← h]
  ext K
  simp only [row, coeff_mk, map_add, coeff_one]
  rcases K with _ | K
  · simp [fa_zero_zero, conv]
  · rw [show 2 * (K + 1) + 0 = (2 * K + 1) + 1 by ring, fa_succ, vanish_fb _ _ (by omega)]
    simp

private theorem row_fb_succ (u : ℕ) :
    row fb (u + 1) = row fd u +
      X * (∑ p ∈ Finset.antidiagonal (u + 1), row fa p.1 * row fd p.2 - row fd (u + 1)) := by
  have h := row_conv fa fd vanish_fa vanish_fd (u + 1)
  rw [fa_zero_zero, Nat.cast_one, map_one, one_mul] at h
  rw [← h]
  ext K
  simp only [row, coeff_mk, map_add]
  rw [show 2 * K + (u + 1) = (2 * K + u) + 1 by ring, fb_succ, Nat.cast_add]

private theorem row_fb_zero :
    row fb 0 = 1 + X * (∑ p ∈ Finset.antidiagonal 0, row fa p.1 * row fd p.2 - row fd 0) := by
  have h := row_conv fa fd vanish_fa vanish_fd 0
  rw [fa_zero_zero, Nat.cast_one, map_one, one_mul] at h
  rw [← h]
  ext K
  simp only [row, coeff_mk, map_add, coeff_one]
  rcases K with _ | K
  · simp [fb_zero_zero, conv]
  · rw [show 2 * (K + 1) + 0 = (2 * K + 1) + 1 by ring, fb_succ, vanish_fd _ _ (by omega)]
    simp

private theorem row_fd_succ (u : ℕ) :
    row fd (u + 1) =
      X * (∑ p ∈ Finset.antidiagonal (u + 1), row fa p.1 * row fd p.2 - row fd (u + 1)) := by
  have h := row_conv fa fd vanish_fa vanish_fd (u + 1)
  rw [fa_zero_zero, Nat.cast_one, map_one, one_mul] at h
  rw [← h]
  ext K
  simp only [row, coeff_mk]
  rw [show 2 * K + (u + 1) = (2 * K + u) + 1 by ring, fd_succ]

private theorem row_fd_zero :
    row fd 0 = 1 + X * (∑ p ∈ Finset.antidiagonal 0, row fa p.1 * row fd p.2 - row fd 0) := by
  have h := row_conv fa fd vanish_fa vanish_fd 0
  rw [fa_zero_zero, Nat.cast_one, map_one, one_mul] at h
  rw [← h]
  ext K
  simp only [row, coeff_mk, map_add, coeff_one]
  rcases K with _ | K
  · simp [fd_zero_zero, conv]
  · rw [show 2 * (K + 1) + 0 = (2 * K + 1) + 1 by ring, fd_succ]
    simp

/-! ### Solving the rows with at most four free positions -/

/-- `1 + X + X^2 + ⋯`, the inverse of `1 - X`. -/
private noncomputable def geom : PowerSeries ℚ := PowerSeries.mk 1

private theorem one_sub_X_mul_geom : (1 - X : PowerSeries ℚ) * geom = 1 := by
  rw [mul_comm]
  exact mk_one_mul_one_sub_eq_one ℚ

private theorem one_sub_X_ne_zero : (1 - X : PowerSeries ℚ) ≠ 0 := by
  intro h
  have := congrArg (coeff 0) h
  simp at this

private theorem eq_zero_of_eq_X_mul {E F : PowerSeries ℚ} (h : E = X * F * E) : E = 0 := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [h, map_zero]
    rcases n with _ | n
    · simp
    · rw [mul_assoc, coeff_succ_X_mul, coeff_mul]
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_antidiagonal] at hx
      rw [ih x.2 (by omega), map_zero, mul_zero]

private theorem row_fa_four :
    row fa 4 = (2 * X + 12 * X ^ 2 - 17 * X ^ 3 + 10 * X ^ 4 - 2 * X ^ 5) * geom ^ 7 := by
  have hq := one_sub_X_mul_geom
  have hA0 : row fa 0 = 1 := by
    have h := row_fa_zero
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at h
    have hE : row fa 0 - 1 = X * row fa 0 * (row fa 0 - 1) := by linear_combination h
    exact sub_eq_zero.1 (eq_zero_of_eq_X_mul hE)
  have hD0 : row fd 0 = 1 := by
    have h := row_fd_zero
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hA0] at h
    linear_combination h
  have hB0 : row fb 0 = 1 := by
    have h := row_fb_zero
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hA0, hD0] at h
    linear_combination h
  have hA1 : row fa 1 = geom := by
    have h := row_fa_succ 0
    simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, hA0, hB0] at h
    linear_combination geom * h - row fa 1 * hq
  have hD1 : row fd 1 = X * geom := by
    have h := row_fd_succ 0
    simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, hA0, hA1, hD0] at h
    linear_combination h
  have hB1 : row fb 1 = X * geom + 1 := by
    have h := row_fb_succ 0
    simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, hA0, hA1, hD0, hD1] at h
    linear_combination h
  have hA2 : row fa 2 = geom ^ 3 := by
    have h := row_fa_succ 1
    simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, hA0, hA1, hB1] at h
    linear_combination geom * h + (-row fa 2 - geom ^ 2 - geom) * hq
  have hD2 : row fd 2 = X ^ 2 * geom ^ 2 + X * geom ^ 3 := by
    have h := row_fd_succ 1
    simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, hA0, hA1, hA2, hD0, hD1] at h
    linear_combination h
  have hB2 : row fb 2 = X ^ 2 * geom ^ 2 + X * geom ^ 3 + X * geom := by
    have h := row_fb_succ 1
    simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, hA0, hA1, hA2, hD0, hD1, hD2] at h
    linear_combination h
  have hA3 : row fa 3 = X ^ 3 * geom ^ 5 - 3 * X ^ 2 * geom ^ 5 + 4 * X * geom ^ 5 := by
    have h := row_fa_succ 2
    simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, hA0, hA1, hA2, hB2] at h
    linear_combination geom * h +
      (X ^ 2 * geom ^ 4 - 2 * X * geom ^ 4 - X * geom ^ 3 - X * geom ^ 2 - row fa 3) * hq
  have hB3 : row fb 3 = X ^ 4 * geom ^ 5 - 3 * X ^ 3 * geom ^ 5 + X ^ 3 * geom ^ 3 +
      4 * X ^ 2 * geom ^ 5 + 2 * X ^ 2 * geom ^ 4 + X ^ 2 * geom ^ 2 + X * geom ^ 3 := by
    have h := row_fb_succ 2
    simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, hA0, hA1, hA2, hA3, hD0, hD1, hD2] at h
    linear_combination h
  have h := row_fa_succ 3
  simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, hA0, hA1, hA2, hA3, hB3] at h
  linear_combination geom * h +
    (-2 * X ^ 4 * geom ^ 6 + 6 * X ^ 3 * geom ^ 6 + X ^ 3 * geom ^ 5 - 5 * X ^ 2 * geom ^ 6 -
      2 * X ^ 2 * geom ^ 5 - X ^ 2 * geom ^ 4 - X ^ 2 * geom ^ 3 - X * geom ^ 6 - X * geom ^ 5 -
      X * geom ^ 4 - row fa 4) * hq

/-! ### Coefficients -/

/-- The closed form at `n = 2K + 4`. -/
private def closedForm (K : ℕ) : ℚ :=
  ((2 * K + 4 : ℚ) - 2) * ((2 * K + 4 : ℚ) - 4) / 9216 *
    ((2 * K + 4 : ℚ) ^ 4 + 12 * (2 * K + 4 : ℚ) ^ 3 + 68 * (2 * K + 4 : ℚ) ^ 2 -
      288 * (2 * K + 4 : ℚ) - 2304)

private theorem one_sub_X_pow_mul_closedForm :
    (1 - X : PowerSeries ℚ) ^ 7 * PowerSeries.mk closedForm =
      2 * X ^ 1 + 12 * X ^ 2 - 17 * X ^ 3 + 10 * X ^ 4 - 2 * X ^ 5 := by
  have hexp : (1 - X : PowerSeries ℚ) ^ 7 = 1 - 7 * X ^ 1 + 21 * X ^ 2 - 35 * X ^ 3 +
      35 * X ^ 4 - 21 * X ^ 5 + 7 * X ^ 6 - X ^ 7 := by ring
  rw [hexp]
  ext K
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_sub, map_add, coeff_ofNat_mul,
    coeff_X_pow_mul', coeff_X_pow, coeff_mk]
  rcases Nat.lt_or_ge K 7 with hK | hK
  · interval_cases K <;> simp [closedForm] <;> norm_num
  · obtain ⟨L, rfl⟩ : ∃ L, K = L + 7 := ⟨K - 7, by omega⟩
    simp only [show 1 ≤ L + 7 by omega, show 2 ≤ L + 7 by omega, show 3 ≤ L + 7 by omega,
      show 4 ≤ L + 7 by omega, show 5 ≤ L + 7 by omega, show 6 ≤ L + 7 by omega,
      show 7 ≤ L + 7 by omega, ↓reduceIte, show L + 7 ≠ 1 by omega, show L + 7 ≠ 2 by omega,
      show L + 7 ≠ 3 by omega, show L + 7 ≠ 4 by omega, show L + 7 ≠ 5 by omega,
      show L + 7 - 1 = L + 6 by omega, show L + 7 - 2 = L + 5 by omega,
      show L + 7 - 3 = L + 4 by omega, show L + 7 - 4 = L + 3 by omega,
      show L + 7 - 5 = L + 2 by omega, show L + 7 - 6 = L + 1 by omega,
      show L + 7 - 7 = L by omega]
    unfold closedForm
    push_cast
    ring

private theorem row_fa_four_eq : row fa 4 = PowerSeries.mk closedForm := by
  have hq := one_sub_X_mul_geom
  have h7 : (1 - X : PowerSeries ℚ) ^ 7 * row fa 4 =
      2 * X ^ 1 + 12 * X ^ 2 - 17 * X ^ 3 + 10 * X ^ 4 - 2 * X ^ 5 := by
    rw [row_fa_four]
    linear_combination (2 * X + 12 * X ^ 2 - 17 * X ^ 3 + 10 * X ^ 4 - 2 * X ^ 5) *
      (1 + (1 - X) * geom + ((1 - X) * geom) ^ 2 + ((1 - X) * geom) ^ 3 +
        ((1 - X) * geom) ^ 4 + ((1 - X) * geom) ^ 5 + ((1 - X) * geom) ^ 6) * hq
  exact mul_left_cancel₀ (pow_ne_zero 7 one_sub_X_ne_zero)
    (h7.trans one_sub_X_pow_mul_closedForm.symm)

end Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksKSaturatedCountOneOfEven

namespace WantedExt.Biology.ComputationalBiology.SaturatedRegularSimpleStacksWanted

open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks
open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksKSaturatedCountOneOfEven
open PowerSeries

/-- **Number of 1-saturated 2-regular simple stacks on an even number of vertices.** For every
even natural number `n` with $n \ge 2$, the number of 1-saturated 2-regular simple stacks on $[n]$
is

$$LO_1(n) = \frac{(n-2)(n-4)}{9216}\,(n^4 + 12n^3 + 68n^2 - 288n - 2304).$$

Source: Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Corollary 2, equation (3.7). -/
public theorem kSaturatedCount_one_of_even (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) :
    (kSaturatedCount 1 n : ℚ) = ((n : ℚ) - 2) * ((n : ℚ) - 4) / 9216 *
      ((n : ℚ) ^ 4 + 12 * (n : ℚ) ^ 3 + 68 * (n : ℚ) ^ 2 - 288 * n - 2304) := by
  obtain ⟨m, rfl⟩ := hn
  rcases (by omega : m = 1 ∨ 2 ≤ m) with rfl | hm
  · rw [kSaturatedCount_eq_zero (by norm_num)]
    norm_num
  · obtain ⟨K, rfl⟩ : ∃ K, m = K + 2 := ⟨m - 2, by omega⟩
    have hK : maxArcs 2 (K + 2 + (K + 2)) = K + 1 := by
      rw [maxArcs_eq (by norm_num)]
      omega
    rw [kSaturatedCount_one_eq _ K hK]
    have hcoef : (fa (K + 2 + (K + 2)) K : ℚ) = closedForm K := by
      have h := congrArg (coeff K) row_fa_four_eq
      simp only [row, coeff_mk] at h
      rw [show 2 * K + 4 = K + 2 + (K + 2) by ring] at h
      exact h
    rw [hcoef]
    unfold closedForm
    push_cast
    ring

end WantedExt.Biology.ComputationalBiology.SaturatedRegularSimpleStacksWanted
