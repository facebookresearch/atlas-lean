/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Order.Hom.PowersetCard
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Compact

/-!
# Squared permanents of maximal minors of a rectangular complex matrix

After normalizing the squared row magnitudes, take a maximizer with least sum of squared
entries. Averaging two rows shows its rows coincide. Averaging two coordinates of that common
row, in the resulting elementary symmetric sum, shows it is the uniform probability vector.
-/

@[expose] public section

open Finset

namespace Matrix
namespace RectPermanent

private abbrev Arr (k n : ℕ) := Fin k → Fin n → ℝ
private abbrev Sets (n k : ℕ) := Set.powersetCard (Fin n) k
private abbrev sel {k n : ℕ} (J : Sets n k) := Set.powersetCard.ofFinEmbEquiv.symm J
private abbrev simplex {k n : ℕ} : Set (Arr k n) :=
  {X | (∀ j i, 0 ≤ X j i) ∧ ∀ j, ∑ i, X j i = 1}

private noncomputable def minor {k n : ℕ} (J : Sets n k) (X : Arr k n) :=
  (Matrix.of fun i j ↦ Real.sqrt (X j (sel J i))).permanent

private noncomputable def mix {k n : ℕ} (X : Arr k n) (a b : Fin k) : Arr k n :=
  fun j i ↦ (X j i + X (Equiv.swap a b j) i) / 2

private def energy {k n : ℕ} (X : Arr k n) := ∑ j, ∑ i, X j i ^ 2

private lemma compact {k n : ℕ} : IsCompact (simplex (k := k) (n := n)) := by
  have hcl : IsClosed (simplex (k := k) (n := n)) := by
    have hh : simplex (k := k) (n := n) = (⋂ j, ⋂ i, {X : Arr k n | 0 ≤ X j i}) ∩
        ⋂ j, {X : Arr k n | ∑ i, X j i = 1} := by ext; simp [simplex]
    rw [hh]
    apply IsClosed.inter
    · exact isClosed_iInter fun j ↦ isClosed_iInter fun i ↦ isClosed_le continuous_const
        (by fun_prop)
    · exact isClosed_iInter fun j ↦ isClosed_eq (by fun_prop) continuous_const
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Arr k n)) (b := fun _ _ ↦ 1)) hcl
  intro X h
  refine ⟨h.1, ?_⟩
  intro j i
  exact (single_le_sum (f := X j) (fun k _ ↦ h.1 j k) (mem_univ i)).trans_eq (h.2 j)

private lemma mix_mem {k n : ℕ} {X : Arr k n} (hx : X ∈ simplex) (a b : Fin k) :
    mix X a b ∈ simplex := by
  refine ⟨fun j i ↦ div_nonneg (add_nonneg (hx.1 ..) (hx.1 ..)) (by norm_num), ?_⟩
  intro j
  simp only [mix, ← sum_div, sum_add_distrib, hx.2]
  norm_num

private lemma pair_bound (a b c d u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h₁ : u ^ 2 = (a ^ 2 + b ^ 2) / 2)
    (h₂ : v ^ 2 = (c ^ 2 + d ^ 2) / 2) : a * c + b * d ≤ 2 * u * v := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  calc (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
         nlinarith only [sq_nonneg (a * d - b * c)]
       _ = (2 * u * v) ^ 2 := by rw [mul_pow, mul_pow, h₁, h₂]; ring

-- Within each minor, pair each product with the term from the swapped rows. The two factors
-- obey a Cauchy–Schwarz bound, and the nonnegative remaining factors are unchanged.
private lemma mix_minor {k n : ℕ} (J : Sets n k) {X : Arr k n} (hx : X ∈ simplex)
    {a b : Fin k} (hab : a ≠ b) :
    minor J X ≤ minor J (mix X a b) := by
  classical
  let τ := Equiv.swap a b
  have swap : minor J (fun j ↦ X (τ j)) = minor J X :=
    permanent_permute_rows τ (of fun i j ↦ Real.sqrt (X j (sel J i)))
  have ht (σ : Equiv.Perm (Fin k)) :
      (∏ j, Real.sqrt (X j (sel J (σ j)))) + (∏ j, Real.sqrt (X (τ j) (sel J (σ j)))) ≤
        2 * ∏ j, Real.sqrt (mix X a b j (sel J (σ j))) := by
    let f j := Real.sqrt (X j (sel J (σ j)))
    let g j := Real.sqrt (X (τ j) (sel J (σ j)))
    let h j := Real.sqrt (mix X a b j (sel J (σ j)))
    let T := (univ.erase a).erase b
    have factor (v : Fin k → ℝ) : ∏ j, v j = v a * (v b * ∏ j ∈ T, v j) := by
      rw [← mul_prod_erase _ _ (mem_univ a),
        ← mul_prod_erase _ _ (mem_erase.mpr ⟨Ne.symm hab, mem_univ b⟩)]
    have same (j : Fin k) (hj : j ∈ T) : g j = f j ∧ h j = f j := by
      have hja := (mem_erase.mp (mem_erase.mp hj).2).1
      have hjb := (mem_erase.mp hj).1
      have hz : mix X a b j (sel J (σ j)) = X j (sel J (σ j)) := by
        simp only [mix, Equiv.swap_apply_of_ne_of_ne hja hjb]
        ring
      simp only [g, h, f, τ, hz, Equiv.swap_apply_of_ne_of_ne hja hjb, and_self]
    have eqg := prod_congr (s₁ := T) rfl (fun j hj ↦ (same j hj).1)
    have eqh := prod_congr (s₁ := T) rfl (fun j hj ↦ (same j hj).2)
    have sq (j : Fin k) : (h j) ^ 2 = ((f j) ^ 2 + (g j) ^ 2) / 2 := by
      simp only [h, f, g, Real.sq_sqrt (hx.1 ..), Real.sq_sqrt ((mix_mem hx a b).1 ..)]
      rfl
    have hh := pair_bound (f a) (g a) (f b) (g b) (h a) (h b) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (sq a) (sq b)
    have mulh := mul_le_mul_of_nonneg_right hh
      (prod_nonneg (s := T) (fun j _ ↦ Real.sqrt_nonneg (X j (sel J (σ j)))))
    change (∏ j, f j) + (∏ j, g j) ≤ 2 * ∏ j, h j
    rw [factor f, factor g, factor h, eqg, eqh]
    dsimp only [f] at *
    linarith only [mulh]
  have total := sum_le_sum (s := univ) fun σ _ ↦ ht σ
  simp only [sum_add_distrib, ← Finset.mul_sum] at total
  change minor J X + minor J (fun j ↦ X (τ j)) ≤ 2 * minor J (mix X a b) at total
  rw [swap] at total
  linarith

private lemma mix_rigid {k n : ℕ} (X : Arr k n) (a b : Fin k)
    (hle : energy X ≤ energy (mix X a b)) : X a = X b := by
  let τ := Equiv.swap a b
  let diff (j : Fin k) (i : Fin n) := (X j i - X (τ j) i) ^ 2
  have iden (j : Fin k) (i : Fin n) : diff j i = 2 * (X j i ^ 2 + X (τ j) i ^ 2) -
      4 * (mix X a b j i) ^ 2 := by dsimp [diff, mix, τ]; ring
  have eq : (∑ j, ∑ i, diff j i) = 4 * (energy X - energy (mix X a b)) := by
    simp_rw [iden]
    simp only [sum_sub_distrib, ← Finset.mul_sum, sum_add_distrib, energy]
    rw [Equiv.sum_comp τ (fun j ↦ ∑ i, X j i ^ 2)]
    ring
  have hn (j : Fin k) : 0 ≤ ∑ i, diff j i := sum_nonneg fun i _ ↦ sq_nonneg _
  have hzero : ∑ j, ∑ i, diff j i = 0 :=
    le_antisymm (by linarith only [eq, hle]) (sum_nonneg fun j _ ↦ hn j)
  have row := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ hn j)).mp hzero a (mem_univ _)
  funext i
  have h := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ show 0 ≤ diff a i from sq_nonneg _)).mp row i
    (mem_univ i)
  simpa [diff, τ, sub_eq_zero] using h




-- First maximize the sum of the squared minor permanents. Among those maximizers,
-- minimize the energy so that a smoothing step which preserves the score forces equality.
private noncomputable def total {k n : ℕ} (X : Arr k n) := ∑ J : Sets n k, (minor J X) ^ 2

private lemma minor_nonneg {k n : ℕ} (J : Sets n k) (X : Arr k n) : 0 ≤ minor J X :=
  sum_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _

private lemma balanced {k n : ℕ} (X : Arr k n) (hx : X ∈ simplex) : ∃ Y : Arr k n,
    Y ∈ simplex ∧ total X ≤ total Y ∧ (∀ i j, Y i = Y j) ∧
    ∀ Z : Arr k n, Z ∈ simplex → total Y ≤ total Z → energy Y ≤ energy Z := by
  have cont : Continuous (total (k := k) (n := n)) := by
    change Continuous (fun X : Arr k n ↦ ∑ J : Sets n k,
      (∑ σ : Equiv.Perm (Fin k), ∏ j, Real.sqrt (X j (sel J (σ j)))) ^ 2)
    fun_prop
  obtain ⟨M, hM, hm⟩ := compact.exists_isMaxOn ⟨X, hx⟩ cont.continuousOn
  let K := simplex (k := k) (n := n) ∩ {Z | total Z = total M}
  have kc : IsCompact K := compact.inter_right (isClosed_eq cont continuous_const)
  have ce : Continuous (energy (k := k) (n := n)) := by unfold energy; fun_prop
  obtain ⟨Y, hY, hy⟩ := kc.exists_isMinOn (show K.Nonempty from ⟨M, hM, rfl⟩) ce.continuousOn
  have least (Z : Arr k n) (hz : Z ∈ simplex) (ht : total Y ≤ total Z) : energy Y ≤ energy Z :=
    hy (show Z ∈ K from ⟨hz, le_antisymm (hm hz) (hY.2 ▸ ht)⟩)
  refine ⟨Y, hY.1, (hm hx).trans_eq hY.2.symm, ?_, least⟩
  intro a b
  by_cases hab : a = b
  · rw [hab]
  · apply mix_rigid Y a b
    apply least _ (mix_mem hY.1 a b)
    exact sum_le_sum fun J _ ↦ pow_le_pow_left₀ (minor_nonneg J Y) (mix_minor J hY.1 hab) 2

-- With identical rows the remaining objective is the degree-k elementary symmetric sum.
private noncomputable def esp {n : ℕ} (k : ℕ) (x : Fin n → ℝ) :=
  ∑ J : Sets n k, ∏ i ∈ J.val, x i

private lemma const_total {k n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    total (fun _ : Fin k ↦ x) = (k.factorial : ℝ) ^ 2 * esp k x := by
  have part (J : Sets n k) (σ : Equiv.Perm (Fin k)) :
      (∏ j, Real.sqrt (x (sel J (σ j)))) = ∏ i ∈ J.val, Real.sqrt (x i) := by
    rw [Equiv.prod_comp σ (fun j ↦ Real.sqrt (x (sel J j)))]
    have hm : univ.map (sel J).toEmbedding = J.val := J.val.map_orderEmbOfFin_univ J.prop
    have hp := (prod_map univ (sel J).toEmbedding (fun j ↦ Real.sqrt (x j))).symm
    rw [hm] at hp
    exact hp
  simp only [total, minor, permanent, of_apply, part, sum_const, card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, mul_pow, esp, Finset.mul_sum, ← prod_pow, Real.sq_sqrt (hx _)]

private noncomputable def avg {n : ℕ} (x : Fin n → ℝ) (a b i : Fin n) :=
  (x i + x (Equiv.swap a b i)) / 2

private lemma factor_pair {n : ℕ} (S : Finset (Fin n)) {a b : Fin n} (hab : a ≠ b)
    (v : Fin n → ℝ) : (∏ i ∈ S, v i) = (if a ∈ S then v a else 1) *
      (if b ∈ S then v b else 1) * ∏ i ∈ (S.erase a).erase b, v i := by
  classical
  have step (T : Finset (Fin n)) (i : Fin n) : (∏ j ∈ T, v j) =
      (if i ∈ T then v i else 1) * ∏ j ∈ T.erase i, v j := by
    by_cases hi : i ∈ T
    · simp only [hi, ite_true, mul_prod_erase _ _ hi]
    · simp [hi]
  rw [step S a, step (S.erase a) b]
  simp [Ne.symm hab, mul_assoc]

-- Average two coordinates of the common row. Subsets containing just one of them pair
-- under the swap; subsets containing both gain by the two-variable arithmetic–geometric mean.
private lemma esp_mix {n k : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) {a b : Fin n} (hab : a ≠ b) :
    esp k x ≤ esp k (avg x a b) := by
  classical
  let τ := Equiv.swap a b
  let e : Sets n k ≃ Sets n k := τ.finsetCongr.subtypeEquiv fun S ↦ by
    simp [Set.powersetCard.mem_iff]
  have he : esp k (x ∘ τ) = esp k x := by
    have h (J : Sets n k) : (∏ j ∈ J.val, x (τ j)) = ∏ j ∈ (e J).val, x j :=
      (prod_map J.val τ.toEmbedding x).symm
    simp only [esp, Function.comp_apply, h]
    exact Equiv.sum_comp e (fun J ↦ ∏ j ∈ J.val, x j)
  have pair (S : Finset (Fin n)) :
      (∏ i ∈ S, x i) + (∏ i ∈ S, x (τ i)) ≤ 2 * ∏ i ∈ S, avg x a b i := by
    let T := (S.erase a).erase b
    have swap (j : Fin n) (hj : j ∈ T) : τ j = j :=
      Equiv.swap_apply_of_ne_of_ne (mem_erase.mp (mem_erase.mp hj).2).1 (mem_erase.mp hj).1
    have e₁ := prod_congr (s₁ := T) rfl fun j hj ↦ congrArg x (swap j hj)
    have e₂ : (∏ i ∈ T, avg x a b i) = ∏ i ∈ T, x i := by
      apply prod_congr rfl
      intro j hj
      change (x j + x (τ j)) / 2 = x j
      rw [swap j hj]
      ring
    rw [factor_pair S hab x, factor_pair S hab (fun j ↦ x (τ j)), factor_pair S hab (avg x a b),
      e₁, e₂]
    have ht := prod_nonneg (s := T) (fun j _ ↦ hx j)
    dsimp only [T] at ht ⊢
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb, avg, τ] at ht ⊢ <;>
      nlinarith only [mul_nonneg (sq_nonneg (x a - x b)) ht]
  have hh := sum_le_sum (s := univ) fun J _ ↦ pair (J : Sets n k).val
  simp only [sum_add_distrib, ← Finset.mul_sum] at hh
  change esp k x + esp k (x ∘ τ) ≤ 2 * esp k (avg x a b) at hh
  rw [he] at hh
  linarith

private lemma set_count (n k : ℕ) : Fintype.card (Sets n k) = n.choose k := by
  rw [← Nat.card_eq_fintype_card, Set.powersetCard.card]
  simp

private lemma normalized {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (X : Arr k n) (hx : X ∈ simplex) :
    total X ≤ (n.choose k : ℝ) * (k.factorial : ℝ) ^ 2 / (n : ℝ) ^ k := by
  obtain ⟨Y, hy, hmax, flat, hmin⟩ := balanced X hx
  let j₀ : Fin k := ⟨0, hk⟩
  let x := Y j₀
  have hY : Y = fun _ ↦ x := funext fun j ↦ flat j j₀
  have pos (i) : 0 ≤ x i := hy.1 j₀ i
  have mass : ∑ i, x i = 1 := hy.2 j₀
  have const (a b : Fin n) : x a = x b := by
    by_cases hab : a = b
    · rw [hab]
    let z := avg x a b
    let Z : Arr k n := fun _ ↦ z
    have hz (i) : 0 ≤ z i := div_nonneg (add_nonneg (pos _) (pos _)) (by norm_num)
    have hzsum : ∑ i, z i = 1 := by
      dsimp [z, avg]
      rw [← sum_div, sum_add_distrib, Equiv.sum_comp, mass]
      norm_num
    have hZ : Z ∈ simplex := ⟨fun _ i ↦ hz i, fun _ ↦ hzsum⟩
    have better : total Y ≤ total Z := by
      rw [hY, const_total _ pos]
      change _ ≤ total (fun _ : Fin k ↦ z)
      rw [const_total _ hz]
      exact mul_le_mul_of_nonneg_left (esp_mix x pos hab) (sq_nonneg _)
    let Yt : Arr n k := fun i j ↦ Y j i
    have ht : energy Yt ≤ energy (mix Yt a b) := by
      have e₁ : energy Yt = energy Y := sum_comm
      have e₂ : energy (mix Yt a b) = energy Z := by
        dsimp [energy, mix, Yt, Z, z, avg]
        rw [hY]
        exact sum_comm
      rw [e₁, e₂]
      exact hmin Z hZ better
    exact congrFun (mix_rigid Yt a b ht) j₀
  have val (i : Fin n) : x i = (n : ℝ)⁻¹ := by
    have h : (∑ j : Fin n, x j) = ∑ _ : Fin n, x i := sum_congr rfl fun j _ ↦ const j i
    rw [mass, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp [hn]
    linarith only [h]
  have hesp : esp k x = (n.choose k : ℝ) * ((n : ℝ)⁻¹) ^ k := by
    simp only [esp, val, prod_const, Set.powersetCard.card_eq, sum_const, card_univ, set_count,
      nsmul_eq_mul]
  refine hmax.trans ?_
  rw [hY, const_total x pos, hesp, inv_pow, div_eq_mul_inv]
  apply le_of_eq
  ring

private lemma minor_abs {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℂ) (J : Sets n k) :
    ‖(A.submatrix id (sel J)).permanent‖ ≤
      ∑ σ : Equiv.Perm (Fin k), ∏ j, ‖A j (sel J (σ j))‖ := by
  rw [← permanent_transpose]
  simpa only [permanent, transpose_apply, submatrix_apply, id_eq, norm_prod] using
    norm_sum_le univ (fun σ : Equiv.Perm (Fin k) ↦ ∏ j, A j (sel J (σ j)))

end RectPermanent

open RectPermanent in
/-- **Sharp sum-of-squares bound for maximal permanental minors.**
Let $1\le k\le n$ and let $A$ be a complex $k$-by-$n$ matrix. For a $k$-element column set $J$,
write $A_J$ for the submatrix using all rows and those columns in increasing order. Then
$\sum_{|J|=k}|\operatorname{per}(A_J)|^2\le\binom nk(k!)^2 n^{-k}\prod_i\|A_{i,:}\|_2^2$.
The all-ones rectangular matrix attains equality.

Source: E. Carlen, E. H. Lieb and M. Loss, *An inequality of Hadamard type for permanents*,
Methods and Applications of Analysis 13 (2006), no. 1, 1–18
(https://doi.org/10.4310/MAA.2006.v13.n1.a1), read in arXiv:math/0508096v1, §3, Theorem 3.1,
(3.1) and (3.3), p. 9 (https://arxiv.org/pdf/math/0508096v1#page=9); the proof reduces to
nonnegative entries on p. 10. Here the bound is squared, each complex minor is bounded using
its entrywise moduli, and the all-ones witness is checked directly. -/
theorem rectangular_permanent_minor_bound {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    let F := fun A : Matrix (Fin k) (Fin n) ℂ ↦ ∑ J : Set.powersetCard (Fin n) k,
      ‖(A.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm J)).permanent‖ ^ 2
    let C := (n.choose k : ℝ) * (k.factorial : ℝ) ^ 2 / (n : ℝ) ^ k
    let E := fun A : Matrix (Fin k) (Fin n) ℂ ↦ ∏ i, ∑ j, ‖A i j‖ ^ 2
    let O : Matrix (Fin k) (Fin n) ℂ := of fun _ _ ↦ 1
    (∀ A, F A ≤ C * E A) ∧ F O = C * E O := by
  intro F C E O
  constructor
  · intro A
    let c (j : Fin k) := ∑ i, ‖A j i‖ ^ 2
    have hc (j : Fin k) : 0 ≤ c j := sum_nonneg fun i _ ↦ sq_nonneg _
    by_cases hz : ∃ j, c j = 0
    · obtain ⟨j, hj⟩ := hz
      have hrow (i : Fin n) : A j i = 0 :=
        norm_eq_zero.mp ((sum_sq_eq_zero_iff univ _).mp hj i (mem_univ i))
      have hh (J : Sets n k) : ‖(A.submatrix id (sel J)).permanent‖ = 0 := by
        apply le_antisymm _ (norm_nonneg _)
        refine (minor_abs A J).trans ?_
        have hzero (σ : Equiv.Perm (Fin k)) : (∏ i, ‖A i (sel J (σ i))‖) = 0 :=
          prod_eq_zero (mem_univ j) (by rw [hrow, norm_zero])
        simp [hzero]
      change (∑ J : Sets n k, ‖(A.submatrix id (sel J)).permanent‖ ^ 2) ≤ C * ∏ j, c j
      simp only [hh, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero,
        prod_eq_zero (mem_univ j) hj, mul_zero, le_refl]
    · push Not at hz
      let X : Arr k n := fun j i ↦ ‖A j i‖ ^ 2 / c j
      have hx : X ∈ simplex := by
        refine ⟨fun j i ↦ div_nonneg (sq_nonneg _) (hc j), ?_⟩
        intro j
        dsimp [X]
        rw [← sum_div]
        exact div_self (hz j)
      have fac (j : Fin k) (i : Fin n) : Real.sqrt (X j i) * Real.sqrt (c j) = ‖A j i‖ := by
        dsimp only [X]
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
          div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (hc j) (Ne.symm (hz j))))]
      have hh (J : Sets n k) :
          ‖(A.submatrix id (sel J)).permanent‖ ^ 2 ≤ (minor J X) ^ 2 * ∏ j, c j := by
        have h := minor_abs A J
        have he : (minor J X) * (∏ j, Real.sqrt (c j)) =
            ∑ σ : Equiv.Perm (Fin k), ∏ j, ‖A j (sel J (σ j))‖ := by
          simp only [minor, permanent, of_apply, Finset.sum_mul, ← prod_mul_distrib, fac]
        rw [← he] at h
        simpa only [mul_pow, ← prod_pow, Real.sq_sqrt (hc _)] using
          pow_le_pow_left₀ (norm_nonneg _) h 2
      have hsum := sum_le_sum (s := univ) fun J _ ↦ hh J
      rw [← Finset.sum_mul] at hsum
      exact hsum.trans (mul_le_mul_of_nonneg_right (normalized hk hkn X hx)
        (prod_nonneg fun j _ ↦ hc j))
  · have hperm (J : Sets n k) : (O.submatrix id (sel J)).permanent = (k.factorial : ℂ) := by
      simp [O, permanent, submatrix_apply, Fintype.card_perm]
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    change (∑ J : Sets n k, ‖(O.submatrix id (sel J)).permanent‖ ^ 2) = C * E O
    simp only [hperm, sum_const, card_univ, set_count, nsmul_eq_mul]
    simp [C, E, O, hn]

end Matrix
