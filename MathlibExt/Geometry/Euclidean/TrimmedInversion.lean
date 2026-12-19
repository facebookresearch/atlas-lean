/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lipschitz bounds for sphere inversion after deleting sample points

A pair of distinct points away from the center imposes a bound involving the product of its
two radii. When the samples are sorted by radius, deleting a prefix maximizes the smallest
surviving product. Ties among the radii need not be broken in any particular way.
-/

public section

open Set Metric
open scoped NNReal

namespace EuclideanGeometry

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private theorem lip_pairs {S : Set P} {c : P} (hc : c ∉ S) {R : ℝ} {K : ℝ≥0} :
    LipschitzOnWith K (inversion c R) S ↔
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R ^ 2 ≤ K * (dist x c * dist y c) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  have hpos {x : P} (hx : x ∈ S) : 0 < dist x c := dist_pos.mpr (fun h ↦ hc (h ▸ hx))
  constructor
  · intro h x hx y hy hxy
    have hh := h x hx y hy
    rw [dist_inversion_inversion (dist_pos.mp (hpos hx)) (dist_pos.mp (hpos hy))] at hh
    exact (div_le_iff₀ (mul_pos (hpos hx) (hpos hy))).mp
      ((mul_le_mul_iff_left₀ (dist_pos.mpr hxy)).mp hh)
  · intro h x hx y hy
    rcases eq_or_ne x y with rfl | hxy
    · simp
    rw [dist_inversion_inversion (dist_pos.mp (hpos hx)) (dist_pos.mp (hpos hy))]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (mul_pos (hpos hx) (hpos hy))).mpr
      (h x hx y hy hxy)) dist_nonneg

/-- **Sphere inversion is Lipschitz on a punctured set exactly when it stays away from the pole.**
Let $S$ omit the center $c$ of an inversion of nonzero radius in a real inner product affine
space. The restriction to $S$ has a finite Lipschitz constant if and only if the closure of
$S$ still omits $c$.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §3.4, Exercises 3.4.3–4, p. 143,
https://www.jirka.org/ra/, asks about the reciprocal on two positive rays. This criterion
applies to arbitrary sets away from an inversion center. -/
theorem exists_lipschitzOnWith_inversion_iff {S : Set P} {c : P} (hc : c ∉ S) {R : ℝ}
    (hR : R ≠ 0) : (∃ K, LipschitzOnWith K (inversion c R) S) ↔ c ∉ closure S := by
  constructor
  · rintro ⟨K, hK⟩ hcl
    obtain ⟨a, ha, _⟩ := mem_closure_iff.mp hcl 1 zero_lt_one
    have hd : 0 < dist a c := dist_pos.mpr fun h ↦ hc (h ▸ ha)
    let D := ((K : ℝ) + 1) * dist a c
    have hD : 0 < D := mul_pos (by positivity) hd
    obtain ⟨x, hx, hnear⟩ := mem_closure_iff.mp hcl _
      (lt_min hd (div_pos (sq_pos_of_ne_zero hR) hD))
    rw [dist_comm c x] at hnear
    obtain ⟨hlt, hsmall⟩ := lt_min_iff.mp hnear
    have hxa : x ≠ a := fun h ↦ hlt.ne (h ▸ rfl)
    have hprod := (lip_pairs hc).mp hK x hx a ha hxa
    have hupper := (lt_div_iff₀ hD).mp hsmall
    dsimp [D] at hupper
    nlinarith [mul_nonneg (dist_nonneg (x := x) (y := c)) hd.le]
  · intro hcl
    have h := mt (Metric.mem_closure_iff (s := S) (a := c)).mpr hcl
    push Not at h
    obtain ⟨r, hr, hsep⟩ := h
    let K : ℝ≥0 := ⟨R ^ 2 / (r * r), by positivity⟩
    refine ⟨K, (lip_pairs hc).mpr ?_⟩
    intro x hx y hy _
    have hxy : r * r ≤ dist x c * dist y c := by
      rw [dist_comm x c, dist_comm y c]
      exact mul_le_mul (hsep x hx) (hsep y hy) hr.le (hr.le.trans (hsep x hx))
    calc R ^ 2 = (K : ℝ) * (r * r) := (div_mul_cancel₀ _ (mul_pos hr hr).ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hxy K.2

private lemma two_survivors {m : ℕ} {D : Finset ℕ} (hd : D.card ≤ m) :
    ∃ i j : ℕ, i < j ∧ j < m + 2 ∧ i ∉ D ∧ j ∉ D := by
  let T := Finset.range (m + 2)
  have h₁ := Finset.card_sdiff_add_card_inter T D
  have h₂ := Finset.card_le_card (Finset.inter_subset_right (s₁ := T) (s₂ := D))
  have hT : T.card = m + 2 := Finset.card_range _
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (T \ D).card)
  obtain ⟨ha, ha'⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hb, hb'⟩ := Finset.mem_sdiff.mp hb
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a, b, h, Finset.mem_range.mp hb, ha', hb'⟩
  · exact ⟨b, a, h, Finset.mem_range.mp ha, hb', ha'⟩

/-- **Optimal Lipschitz bound for inversion after trimming a finite sample.**
Let $p_0,\ldots,p_{N-1}$ be distinct points away from $c$, sorted by nondecreasing distance
to $c$, and write $d_i=d(p_i,c)$. If $m+2\le N$, deleting at most $m$ indices can make the
inversion of radius $R$ have Lipschitz constant at most $K$ on the remaining points exactly
when $R^2\le K d_m d_{m+1}$. Indices start at zero.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §3.4, Exercises 3.4.3–4, p. 143,
https://www.jirka.org/ra/, poses the Lipschitz question for reciprocal rays, not the problem
of choosing which sample points to omit. -/
theorem exists_trim_lipschitzOnWith_inversion_iff (p : ℕ → P) (c : P) {N m : ℕ} (hm : m + 2 ≤ N)
    (hinj : InjOn p (Iio N)) (hp : ∀ i < N, p i ≠ c) (hs : MonotoneOn (fun i ↦ dist (p i) c)
      (Iio N)) (R : ℝ) (K : ℝ≥0) :
    (∃ D : Finset ℕ, D.card ≤ m ∧ LipschitzOnWith K (inversion c R)
      (p '' {i | i < N ∧ i ∉ D})) ↔ R ^ 2 ≤ K * (dist (p m) c * dist (p (m + 1)) c) := by
  have avoids (D : Finset ℕ) : c ∉ p '' {i | i < N ∧ i ∉ D} := by
    rintro ⟨i, hi, he⟩; exact hp i hi.1 he
  constructor
  · rintro ⟨D, hD, hK⟩
    obtain ⟨i, j, hij, hj, hiD, hjD⟩ := two_survivors hD
    have hiN : i < N := by omega
    have hjN : j < N := by omega
    have hs' := (lip_pairs (avoids D)).mp hK (p i) ⟨i, ⟨hiN, hiD⟩, rfl⟩
      (p j) ⟨j, ⟨hjN, hjD⟩, rfl⟩ (fun he ↦ hij.ne (hinj hiN hjN he))
    exact hs'.trans (mul_le_mul_of_nonneg_left (mul_le_mul
      (hs hiN (show m < N by omega) (by omega)) (hs hjN (show m + 1 < N by omega) (by omega))
      dist_nonneg dist_nonneg) K.2)
  · intro h
    refine ⟨Finset.range m, (Finset.card_range _).le, (lip_pairs (avoids _)).mpr ?_⟩
    rintro _ ⟨i, ⟨hiN, hiD⟩, rfl⟩ _ ⟨j, ⟨hjN, hjD⟩, rfl⟩ hne
    have hi := Nat.le_of_not_gt (mt Finset.mem_range.mpr hiD)
    have hj := Nat.le_of_not_gt (mt Finset.mem_range.mpr hjD)
    have pair {a b : ℕ} (ha : m ≤ a) (hab : a < b) (hb : b < N) :
        R ^ 2 ≤ K * (dist (p a) c * dist (p b) c) :=
      h.trans (mul_le_mul_of_nonneg_left (mul_le_mul
        (hs (show m < N by omega) (hab.trans hb) ha)
        (hs (show m + 1 < N by omega) hb (by omega)) dist_nonneg dist_nonneg) K.2)
    rcases lt_trichotomy i j with hij | hij | hij
    · exact pair hi hij hjN
    · exact (hne (congrArg p hij)).elim
    · rw [mul_comm (dist (p i) c)]
      exact pair hj hij hiN

/-- **A strict radial cutoff forces the optimal deleted prefix for sphere inversion.**
Consider distinct samples sorted by radius $d_i=d(p_i,c)>0$, with $m+2\le N$. Suppose the
inversion radius is nonzero and every radius before index $m$ is strictly smaller than $d_m$.
If deleting at most $m$ indices attains the bound $K d_m d_{m+1}=R^2$, then the deleted
indices are exactly $0,\ldots,m-1$.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §3.4, Exercises 3.4.3–4, p. 143,
https://www.jirka.org/ra/, studies real reciprocal rays, not uniqueness of a sample deletion. -/
theorem trim_eq_prefix_of_lipschitzOnWith_inversion (p : ℕ → P) (c : P) {N m : ℕ}
    (hm : m + 2 ≤ N) (hinj : InjOn p (Iio N)) (hp : ∀ i < N, p i ≠ c)
    (hs : MonotoneOn (fun i ↦ dist (p i) c) (Iio N))
    (hgap : ∀ i < m, dist (p i) c < dist (p m) c) {R : ℝ} (hR : R ≠ 0) {K : ℝ≥0}
    (he : R ^ 2 = K * (dist (p m) c * dist (p (m + 1)) c)) {D : Finset ℕ} (hd : D.card ≤ m)
    (hK : LipschitzOnWith K (inversion c R) (p '' {i | i < N ∧ i ∉ D})) : D = Finset.range m := by
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le _ ((Finset.card_range m).symm ▸ hd)
  intro i hi
  have hi' := Finset.mem_range.mp hi
  by_contra hiD
  obtain ⟨a, b, hab, hb, haD, hbD⟩ := two_survivors hd
  have hex : ∃ j, j < m + 2 ∧ j ∉ D ∧ i ≠ j := by
    by_cases e : i = b
    · exact ⟨a, hab.trans hb, haD, e ▸ hab.ne'⟩
    · exact ⟨b, hb, hbD, e⟩
  obtain ⟨j, hj, hjD, hij⟩ := hex
  have hiN : i < N := by omega
  have hjN : j < N := by omega
  have hc : c ∉ p '' {k | k < N ∧ k ∉ D} := by rintro ⟨k, hk, e⟩; exact hp k hk.1 e
  have hpair := (lip_pairs hc).mp hK (p i) ⟨i, ⟨hiN, hiD⟩, rfl⟩
    (p j) ⟨j, ⟨hjN, hjD⟩, rfl⟩ (fun e ↦ hij (hinj hiN hjN e))
  have hpos : 0 < (K : ℝ) := by
    refine lt_of_le_of_ne K.2 ?_
    intro hz; rw [← hz, zero_mul] at he; exact (sq_pos_of_ne_zero hR).ne' he
  have hprod := mul_lt_mul_of_pos_right (hgap i hi') (dist_pos.mpr (hp j hjN))
  have hle := mul_le_mul_of_nonneg_left (hs hjN (show m + 1 < N by omega) (by omega))
    (dist_nonneg (x := p m) (y := c))
  exact (mul_lt_mul_of_pos_left (hprod.trans_le hle) hpos).not_ge (he ▸ hpair)

end EuclideanGeometry
