/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WeightedProjectiveSimplexReflexive
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Case (viii) of the three-supported classification

The support remainder equations imply reflexivity, and together with the equation for `x_3`
they force the parameter `k` to be one.
A lattice point on a facet then obstructs integer decomposition.

## References

* Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
  Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
  A60, Theorem 9.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Support triples of the three-supported classification.** For a case index $c \in \mathbb{N}$,
natural numbers $k, s$ and a triple $x = (x_1, x_2, x_3)$ of natural numbers, the support triple
$F_c(k, s; x) \in \mathbb{N}^3$ is defined case by case, and $k, s$ enter only when $c \ge 7$.
For $c = 0$ it is $(1, 1 + x_1, (1 + x_1)(1 + x_2))$. For $c = 1$ it is
$(1 + x_2, 1 + x_1(1 + x_2), (1 + x_1(1 + x_2))(1 + x_2))$. For $c = 2$ it is
$((1 + x_2)(1 + x_3), 1 + x_1(1 + x_2)(1 + x_3), (1 + x_1(1 + x_2)(1 + x_3))(1 + x_2))$.
For $c = 3$ it is $(1, (1 + x_1)(1 + x_3), (1 + x_1)(1 + x_2(1 + x_3)))$. For $c = 4$ it is
$(1 + (1 + x_3)x_2, (1 + x_3)(1 + x_1(1 + (1 + x_3)x_2)),
(1 + (1 + (1 + x_3)x_2)x_1)(1 + (1 + x_3)x_2))$. For $c = 5$ it is
$((1 + x_3)(1 + (1 + x_3)x_2), (1 + x_3)(1 + x_1(1 + x_3)(1 + (1 + x_3)x_2)),
(1 + (1 + x_3)(1 + (1 + x_3)x_2)x_1)(1 + (1 + x_3)x_2))$. For $c = 6$ it is
$(1 + x_3, (1 + x_3)(1 + x_1(1 + x_3)), (1 + (1 + x_3)x_1)(1 + (1 + x_3)x_2))$. For every
$c \ge 7$ it is
$(1 + kx_2, (skx_2 + s + k)(1 + x_1(1 + kx_2)), (1 + x_1(1 + kx_2))(1 + x_2(skx_2 + s + k)))$.

The cases $c = 0, \dots, 6$ are forms (i)–(vii) of the source's Theorem 9 and $c \ge 7$ is form
(viii).

Source: Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
A60, Theorem 9. -/
public def threeSupportFamily (case k s : ℕ) (x : Fin 3 → ℕ) : Fin 3 → ℕ :=
  match case with
  | 0 => ![1, 1 + x 0, (1 + x 0) * (1 + x 1)]
  | 1 => ![1 + x 1, 1 + x 0 * (1 + x 1),
      (1 + x 0 * (1 + x 1)) * (1 + x 1)]
  | 2 => ![(1 + x 1) * (1 + x 2),
      1 + x 0 * (1 + x 1) * (1 + x 2),
      (1 + x 0 * (1 + x 1) * (1 + x 2)) * (1 + x 1)]
  | 3 => ![1, (1 + x 0) * (1 + x 2),
      (1 + x 0) * (1 + x 1 * (1 + x 2))]
  | 4 => ![1 + (1 + x 2) * x 1,
      (1 + x 2) * (1 + x 0 * (1 + (1 + x 2) * x 1)),
      (1 + (1 + (1 + x 2) * x 1) * x 0) * (1 + (1 + x 2) * x 1)]
  | 5 => ![(1 + x 2) * (1 + (1 + x 2) * x 1),
      (1 + x 2) * (1 + x 0 * (1 + x 2) * (1 + (1 + x 2) * x 1)),
      (1 + (1 + x 2) * (1 + (1 + x 2) * x 1) * x 0) *
        (1 + (1 + x 2) * x 1)]
  | 6 => ![1 + x 2, (1 + x 2) * (1 + x 0 * (1 + x 2)),
      (1 + (1 + x 2) * x 0) * (1 + (1 + x 2) * x 1)]
  | _ => ![1 + k * x 1,
      (s * k * x 1 + s + k) * (1 + x 0 * (1 + k * x 1)),
      (1 + x 0 * (1 + k * x 1)) * (1 + x 1 * (s * k * x 1 + s + k))]

private theorem support_total_dvd {d : ℕ} (r x : Fin d → ℕ)
    (h : SatisfiesSupportIDPNecessary r x) (j : Fin d) :
    r j ∣ 1 + ∑ i, x i * r i := by
  refine ⟨1 + ∑ i, x i * (r i / r j), ?_⟩
  calc
    1 + ∑ i, x i * r i =
        (1 + ∑ i, x i * (r i % r j)) + r j * ∑ i, x i * (r i / r j) := by
      rw [Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      calc
        x i * r i = x i * (r i % r j + r j * (r i / r j)) :=
          congrArg (x i * ·) (Nat.mod_add_div _ _).symm
        _ = _ := by ring
    _ = r j * (1 + ∑ i, x i * (r i / r j)) := by rw [h j]; ring

private theorem lattice_linear_bound {n : ℕ} (q : Fin n → ℕ) (y : Fin n → ℤ)
    (hy : IsLatticePoint (weightedSimplex q) y) (c : Fin n → ℤ) (b : ℤ)
    (hc : ∀ i, c i ≤ b) (hq : -(∑ i, c i * (q i : ℤ)) ≤ b) :
    ∑ i, c i * y i ≤ b := by
  have hlin : IsLinearMap ℝ (fun z : Fin n → ℝ => ∑ i, (c i : ℝ) * z i) := by
    constructor
    · intro z z'
      simp [mul_add, Finset.sum_add_distrib]
    · intro a z
      simp [Finset.mul_sum, mul_left_comm]
  have hbound : weightedSimplex q ⊆
      {z | ∑ i, (c i : ℝ) * z i ≤ (b : ℝ)} := by
    apply convexHull_min _ (convex_halfSpace_le hlin (b : ℝ))
    rintro z (⟨j, rfl⟩ | hz)
    · simpa [Pi.single_apply] using (show (c j : ℝ) ≤ b by exact_mod_cast hc j)
    · obtain rfl := Set.mem_singleton_iff.mp hz
      simpa [Finset.sum_neg_distrib] using
        (show -(∑ i, (c i : ℝ) * (q i : ℝ)) ≤ b by exact_mod_cast hq)
  have h := hbound hy
  change ∑ i, (c i : ℝ) * (y i : ℝ) ≤ (b : ℝ) at h
  exact_mod_cast h

private theorem facet_obstruction {n : ℕ} (q : Fin n → ℕ) (w : Fin n → ℤ)
    (m D C R B : ℕ) (j l : Fin n) (hm : 1 < m) (hD : 0 < D) (hC : 0 < C)
    (hN : 1 + ∑ i, q i = D * C) (hj : q j = D) (hl : q l = R)
    (hwj : w j = -(B : ℤ)) (hwl : w l = -1)
    (hslack : (m : ℤ) - ∑ i, w i = C * B)
    (hgap : (R : ℤ) * ((B : ℤ) - 1) < D)
    (hfloor : ∀ i, (D : ℤ) * (w i - 1) + q i * B < 0)
    (hw : IsLatticePoint (polytopeDilate m (weightedSimplex q)) w) :
    ¬HasIDP (weightedSimplex q) := by
  intro hidp
  obtain ⟨y, hy, hsum⟩ := hidp m (by omega) w hw
  let c (t : Fin m) : ℤ := 1 - ∑ i, y t i
  have hc (t : Fin m) : 0 ≤ c t := by
    have h := lattice_linear_bound q (y t) (hy t) (fun _ => 1) 1 (by simp) (by
      simp only [one_mul]
      have : 0 ≤ ∑ i, (q i : ℤ) := Finset.sum_nonneg (by intros; positivity)
      omega)
    simp only [one_mul] at h
    exact sub_nonneg.mpr h
  have hfacet (t : Fin m) (i : Fin n) :
      0 ≤ (D : ℤ) * C * y t i + q i * c t := by
    have hN' : 1 + ∑ i, (q i : ℤ) = (D : ℤ) * C := by exact_mod_cast hN
    have h := lattice_linear_bound q (y t) (hy t)
      (fun z : Fin n => (q i : ℤ) - if z = i then (D : ℤ) * C else 0) (q i) (by
        intro z
        split_ifs <;> nlinarith)
      (by
        simp only [Finset.sum_sub_distrib, sub_mul, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum]
        nlinarith [show (0 : ℤ) ≤ q i from Nat.cast_nonneg _])
    simp only [Finset.sum_sub_distrib, sub_mul, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum] at h
    dsimp [c]
    nlinarith
  have hcsum : ∑ t, c t = C * B := by
    simp only [c, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [Finset.sum_comm]
    simpa only [hsum] using hslack
  have hzero (t : Fin m) : (C : ℤ) * y t j + c t = 0 := by
    have hnonneg (t : Fin m) : 0 ≤ (C : ℤ) * y t j + c t := by
      have h := hfacet t j
      rw [hj] at h
      have hD' : (0 : ℤ) < D := by exact_mod_cast hD
      nlinarith
    have hz : ∑ t, ((C : ℤ) * y t j + c t) = 0 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hwj, hcsum]
      ring
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => hnonneg t)).mp hz t
      (Finset.mem_univ t)
  let u (t : Fin m) : ℤ := -y t j
  have hu (t : Fin m) : 0 ≤ u t := by
    have h := hc t
    have hz := hzero t
    have hC' : (0 : ℤ) < C := by exact_mod_cast hC
    dsimp [u]
    nlinarith
  have husum : ∑ t, u t = B := by simp [u, Finset.sum_neg_distrib, hsum, hwj]
  obtain ⟨t, ht⟩ : ∃ t, y t l < 0 := by
    by_contra! h
    have hnn := Finset.sum_nonneg (fun t (_ : t ∈ Finset.univ) => h t)
    rw [hsum, hwl] at hnn
    omega
  have htB : u t = B := by
    have hle : u t ≤ B := husum ▸
      Finset.single_le_sum (fun t _ => hu t) (Finset.mem_univ t)
    have h := hfacet t l
    rw [hl] at h
    have hz := hzero t
    have hC' : (0 : ℤ) < C := by exact_mod_cast hC
    have hD' : (0 : ℤ) < D := by exact_mod_cast hD
    have hRl : 0 ≤ (R : ℤ) := Nat.cast_nonneg R
    have hyneg : y t l ≤ -1 := by omega
    have hct : c t = C * u t := by dsimp [u]; linarith
    rw [hct] at h
    have hbase : 0 ≤ (D : ℤ) * y t l + R * u t :=
      nonneg_of_mul_nonneg_right (by nlinarith only [h] :
        0 ≤ (C : ℤ) * ((D : ℤ) * y t l + R * u t)) hC'
    have : (D : ℤ) ≤ R * u t := by
      nlinarith only [hbase, mul_le_mul_of_nonneg_left hyneg hD'.le]
    have hge : (B : ℤ) ≤ u t := by
      by_contra hlt
      have : u t ≤ (B : ℤ) - 1 := by omega
      nlinarith
    exact le_antisymm hle hge
  have hct : c t = C * B := by
    have hz := hzero t
    dsimp [u] at htB
    nlinarith
  have hwy (i : Fin n) : w i ≤ y t i := by
    have h := hfacet t i
    rw [hct] at h
    have hC' : (0 : ℤ) < C := by exact_mod_cast hC
    have hD' : (0 : ℤ) < D := by exact_mod_cast hD
    have hf := hfloor i
    have hbase : 0 ≤ (D : ℤ) * y t i + q i * B :=
      nonneg_of_mul_nonneg_right (by nlinarith only [h] :
        0 ≤ (C : ℤ) * ((D : ℤ) * y t i + q i * B)) hC'
    by_contra hlt
    have hle : y t i ≤ w i - 1 := by omega
    nlinarith only [hf, hbase, mul_le_mul_of_nonneg_left hle hD'.le]
  have hle := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hwy i)
  dsimp [c] at hct
  have hm' : (1 : ℤ) < m := by exact_mod_cast hm
  omega

private theorem normalized_not_idp (a b s : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hs : 1 ≤ s) :
    ¬HasIDP (weightedSimplexList
      (List.replicate a (b + 1) ++
        List.replicate b ((1 + a * (b + 1)) * (s * (b + 1) + 1)) ++
        List.replicate (s * (b + 1))
          ((1 + a * (b + 1)) * (1 + b * (s * (b + 1) + 1))))) := by
  let R := b + 1
  let T := s * R + 1
  let A := 1 + a * R
  let C := 1 + b * T
  let B := a * T + s + 1
  let E := a * C + (s + 1) * b
  let D := A * T
  let m := s + 1
  let l := List.replicate a R ++ List.replicate b D ++ List.replicate (s * R) (A * C)
  let q : Fin l.length → ℕ := l.get
  let f (v : ℕ) : ℤ := if v = R then -1 else if v = D then -(B : ℤ) else -(E : ℤ)
  let w (i : Fin l.length) : ℤ := f (q i)
  have hR : 0 < R := by dsimp [R]; omega
  have hT : s + 1 < T := by dsimp [T, R]; nlinarith
  have hA : 0 < A := by dsimp [A]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hRD : R < D := by
    have hRA : R < A := by
      dsimp [A]
      nlinarith only [Nat.mul_le_mul_right R ha]
    exact lt_of_lt_of_le hRA (Nat.le_mul_of_pos_right A (by dsimp [T]; positivity))
  have hDC : D < A * C := by
    have hTC : T < C := by
      dsimp [C]
      nlinarith only [Nat.mul_le_mul_right T hb]
    exact Nat.mul_lt_mul_of_pos_left hTC hA
  have hRC : R < A * C := lt_trans hRD hDC
  have hqtypes (i : Fin l.length) : q i = R ∨ q i = D ∨ q i = A * C := by
    have h := l.get_mem i
    simp only [l, List.mem_append, List.mem_replicate] at h
    rcases h with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hsumq : 1 + ∑ i, q i = D * C := by
    rw [← List.sum_ofFn, List.ofFn_get]
    simp only [l, List.sum_append, List.sum_replicate, nsmul_eq_mul]
    dsimp [D, A, C, T, R]
    ring
  have hsumw : ∑ i, w i = -(a : ℤ) - (b : ℤ) * B - (s * R : ℕ) * (E : ℤ) := by
    change (∑ i, f (l.get i)) = _
    rw [← List.sum_ofFn]
    change (List.ofFn (f ∘ l.get)).sum = _
    rw [← List.map_ofFn, List.ofFn_get]
    simp [l, f, ne_of_gt hRD, ne_of_gt hRC, ne_of_gt hDC]
    ring
  have hslack : (m : ℤ) - ∑ i, w i = (C : ℤ) * B := by
    rw [hsumw]
    dsimp [m, C, B, E, A, T, R]
    ring
  have hgap : (R : ℤ) * ((B : ℤ) - 1) < D := by
    dsimp [R, B, D, A, T]
    nlinarith
  have hres (i : Fin l.length) :
      0 ≤ (D : ℤ) * w i + q i * B ∧ (D : ℤ) * w i + q i * B < D := by
    rcases hqtypes i with h | h | h
    · have hw : w i = -1 := by simp [w, f, h]
      rw [hw, h]
      have heq : (D : ℤ) * -1 + R * B = b := by
        dsimp [D, A, R, T, B]; ring
      rw [heq]
      exact ⟨Nat.cast_nonneg b, by exact_mod_cast (show b < D by omega)⟩
    · have hw : w i = -(B : ℤ) := by simp [w, f, h, ne_of_gt hRD]
      rw [hw, h]
      constructor
      · ring_nf; omega
      · ring_nf; exact_mod_cast hD
    · have hw : w i = -(E : ℤ) := by
        simp [w, f, h, ne_of_gt hRC, ne_of_gt hDC]
      rw [hw, h]
      have heq : (D : ℤ) * -(E : ℤ) + (A * C : ℕ) * (B : ℤ) = A * (s + 1) := by
        dsimp [D, E, C, T, R, B]; ring
      rw [heq]
      constructor
      · positivity
      · exact_mod_cast (show A * (s + 1) < D from Nat.mul_lt_mul_of_pos_left hT hA)
  obtain ⟨j, hj⟩ : ∃ j : Fin l.length, q j = D := by
    apply List.get_of_mem
    simp only [l, List.mem_append, List.mem_replicate]
    exact Or.inl (Or.inr ⟨by omega, trivial⟩)
  obtain ⟨z, hz⟩ : ∃ z : Fin l.length, q z = R := by
    apply List.get_of_mem
    simp only [l, List.mem_append, List.mem_replicate]
    exact Or.inl (Or.inl ⟨by omega, trivial⟩)
  have hw : IsLatticePoint (polytopeDilate m (weightedSimplex q)) w := by
    let v : Option (Fin l.length) → ℝ := fun o =>
      o.elim ((B : ℝ) / D) (fun i => (w i : ℝ) + (q i : ℝ) * B / D)
    let vertices : Option (Fin l.length) → (Fin l.length → ℝ) := fun o =>
      o.elim (fun i => -(q i : ℝ)) (fun i => Pi.single i 1)
    have hmpos : (0 : ℝ) < m := by dsimp [m]; positivity
    have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
    have hvpos (o : Option (Fin l.length)) : 0 ≤ v o := by
      cases o with
      | none => dsimp [v]; positivity
      | some i =>
        have h := (hres i).1
        have h' : 0 ≤ (D : ℝ) * (w i : ℝ) + q i * B := by exact_mod_cast h
        dsimp [v]
        have heq : (w i : ℝ) + (q i : ℝ) * B / D =
            ((D : ℝ) * w i + q i * B) / D := by field_simp
        rw [heq]
        exact div_nonneg h' hDpos.le
    have hvsum : ∑ o, v o = m := by
      simp only [Fintype.sum_option, v, Option.elim, Finset.sum_add_distrib,
        ← Finset.sum_div, ← Finset.sum_mul]
      have hN' : 1 + ∑ i, (q i : ℝ) = (D : ℝ) * C := by exact_mod_cast hsumq
      have hslack' : (m : ℝ) - ∑ i, (w i : ℝ) = (C : ℝ) * B := by
        exact_mod_cast hslack
      field_simp
      nlinarith only [hN', hslack']
    have hvvec : ∑ o, v o • vertices o = fun i => (w i : ℝ) := by
      funext i
      simp [Fintype.sum_option, v, vertices, Finset.sum_apply, Pi.single_apply]
      ring
    refine ⟨fun i => (w i : ℝ) / m, ?_, ?_⟩
    · apply mem_convexHull_of_exists_fintype (fun o => v o / m) vertices
      · intro o
        exact div_nonneg (hvpos o) hmpos.le
      · rw [← Finset.sum_div, hvsum]
        exact div_self hmpos.ne'
      · intro o
        cases o with
        | none => exact Or.inr rfl
        | some i => exact Or.inl ⟨i, rfl⟩
      · have heq : (∑ o, (v o / (m : ℝ)) • vertices o) =
            (m : ℝ)⁻¹ • (∑ o, v o • vertices o) := by
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro o _
          rw [smul_smul]
          congr 1
          field_simp
        rw [heq, hvvec]
        funext i
        simp [div_eq_mul_inv, mul_comm]
    · funext i
      dsimp
      field_simp
  exact facet_obstruction q w m D C R B j z (by dsimp [m]; omega) hD hC hsumq hj hz
    (by simp [w, f, hj, ne_of_gt hRD]) (by simp [w, f, hz]) hslack hgap
    (fun i => by have h := (hres i).2; nlinarith only [h]) hw

/-- **Case (viii) of the three-supported classification is reflexive but not IDP.** Let
$x_1, x_2, x_3$ and $k, s$ be positive integers with $x_3 = skx_2 + s - k + 1$, and put
$r_1 = 1 + kx_2$, $r_2 = (skx_2 + s + k)(1 + x_1(1 + kx_2))$ and
$r_3 = (1 + x_1(1 + kx_2))(1 + x_2(skx_2 + s + k))$. Suppose that
$1 + \sum_{i=1}^{3} x_i (r_i \bmod r_j) = r_j$ for $j = 1, 2, 3$. Let $q$ be the weight vector
$(r_1^{x_1}, r_2^{x_2}, r_3^{x_3})$, consisting of $x_1$ copies of $r_1$, then $x_2$ copies of
$r_2$, then $x_3$ copies of $r_3$. Then the weighted projective simplex $\Delta_{(1,q)}$ is
reflexive and does not have the integer decomposition property.

The hypothesis $1 + \sum_i x_i (r_i \bmod r_j) = r_j$ is kept because the equation for $x_3$
alone need not imply it.

Source: Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
A60, Theorem 9. -/
public theorem eighth_three_supported_family_is_not_idp (x : Fin 3 → ℕ) (k s : ℕ)
    (hxpos : ∀ i, 1 ≤ x i) (hk : 1 ≤ k) (hs : 1 ≤ s)
    (hx3 : x 2 = s * k * x 1 + s - k + 1)
    (hnecessary : SatisfiesSupportIDPNecessary (threeSupportFamily 7 k s x) x) :
    IsReflexive (weightedSimplexList (expandSupport (threeSupportFamily 7 k s x) x)) ∧
    ¬HasIDP (weightedSimplexList (expandSupport (threeSupportFamily 7 k s x) x))
    := by
  let r := threeSupportFamily 7 k s x
  have hrpos (i : Fin 3) : 1 ≤ r i := by
    change 0 < r i
    fin_cases i
    · change 0 < 1 + k * x 1
      positivity
    · change 0 < (s * k * x 1 + s + k) * (1 + x 0 * (1 + k * x 1))
      exact Nat.mul_pos (by omega) (by omega)
    · change 0 < (1 + x 0 * (1 + k * x 1)) * (1 + x 1 * (s * k * x 1 + s + k))
      positivity
  have hsupport (v : ℕ) (hv : v ∈ expandSupport r x) : ∃ i, r i = v := by
    obtain ⟨l, hl, hv⟩ := List.mem_flatten.mp hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact ⟨i, (List.mem_replicate.mp hv).2.symm⟩
  have href : IsReflexive (weightedSimplexList (expandSupport r x)) := by
    apply (isReflexive_weightedSimplexList_iff _ (by
      intro v hv
      obtain ⟨i, rfl⟩ := hsupport v hv
      exact hrpos i)).mpr
    intro v hv
    obtain ⟨i, rfl⟩ := hsupport v hv
    rw [sum_expandSupport]
    exact support_total_dvd r x hnecessary i
  refine ⟨href, ?_⟩
  let A := 1 + x 0 * (1 + k * x 1)
  let T := s * k * x 1 + s + k
  let C := 1 + x 1 * T
  have hA : 0 < A := by dsimp [A]; positivity
  have hkbound : k ≤ s * k * x 1 + s := by
    have hsk : k ≤ s * k := by nlinarith
    have hmul : s * k ≤ s * k * x 1 := by nlinarith [hxpos 1]
    omega
  have hx3' : x 2 + k = s * k * x 1 + s + 1 := by omega
  have ht : x 2 + 2 * k = T + 1 := by dsimp [T]; omega
  have hN : 1 + ∑ i, x i * r i = A * (C * (x 2 + 1)) := by
    simp [r, threeSupportFamily, Fin.sum_univ_succ]
    dsimp [A, C, T]
    ring
  have hd : A * T ∣ A * (C * (x 2 + 1)) := by
    have h := support_total_dvd r x hnecessary 1
    rw [hN] at h
    simpa [r, threeSupportFamily, A, T, Nat.mul_comm] using h
  have hdT : T ∣ C * (x 2 + 1) := (Nat.mul_dvd_mul_iff_left hA).mp hd
  have hdsmall : T ∣ x 2 + 1 := by
    have heq : C * (x 2 + 1) = T * (x 1 * (x 2 + 1)) + (x 2 + 1) := by
      dsimp [C]
      ring
    rw [heq] at hdT
    exact (Nat.dvd_add_iff_right (dvd_mul_right T (x 1 * (x 2 + 1)))).mpr hdT
  have htle : T ≤ x 2 + 1 := Nat.le_of_dvd (by omega) hdsmall
  have hk1 : k = 1 := by omega
  subst k
  have hx2 : x 2 = s * (x 1 + 1) := by
    have heq : s * (x 1 + 1) = s * x 1 + s := by ring
    simp only [Nat.mul_one] at hx3'
    omega
  have hweights : expandSupport (threeSupportFamily 7 1 s x) x =
      List.replicate (x 0) (x 1 + 1) ++
        List.replicate (x 1) ((1 + x 0 * (x 1 + 1)) * (s * (x 1 + 1) + 1)) ++
        List.replicate (s * (x 1 + 1))
          ((1 + x 0 * (x 1 + 1)) * (1 + x 1 * (s * (x 1 + 1) + 1))) := by
    simp [expandSupport, threeSupportFamily, List.ofFn_succ, hx2, Nat.mul_add,
      Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.mul_comm]
  rw [hweights]
  exact normalized_not_idp (x 0) (x 1) s (hxpos 0) (hxpos 1) hs


end

end MetaMathlibExt
