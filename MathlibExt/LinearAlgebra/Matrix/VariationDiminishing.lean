/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.PositiveMinors
public import Mathlib.Data.List.SignVariations
import MathlibExt.LinearAlgebra.Matrix.Compound
import Mathlib.Tactic

/-!
# Strict total positivity diminishes sign variation

Count sign changes in the input after deleting zeros. Count them in the output even if each zero
is given the sign that maximizes the count. Grouping the input by its constant-sign runs produces
a rectangular matrix with positive maximal minors. An extra alternation in its output would
contradict the signed cofactor dependence among any one more than that many rows.
-/

open Matrix Finset

namespace Matrix

/-- **Lower sign variation.** Delete every zero entry of the real vector, then count changes
between consecutive signs. The zero vector has count zero.

Source: E. Bar-Shalom, O. Dalin and M. Margaliot, *Compound matrices in systems and control
theory: a tutorial*, Math. Control Signals Systems 35 (2023), no. 3, 467–521
(https://doi.org/10.1007/s00498-023-00351-8), read in
[arXiv:2204.00676v1, §III-C, p. 10](https://arxiv.org/pdf/2204.00676v1#page=10), definition of
$s^-$ before Eq. (17). -/
@[expose] public noncomputable def lowerSignVariations {n : ℕ} (x : Fin n → ℝ) : ℕ :=
  (List.ofFn x).signVariations

/-- **Upper sign variation.** Replace each zero coordinate independently by $+1$ or $-1$,
leaving the other entries unchanged, and take the largest resulting number of sign changes.

Source: E. Bar-Shalom, O. Dalin and M. Margaliot, *Compound matrices in systems and control
theory: a tutorial*, Math. Control Signals Systems 35 (2023), no. 3, 467–521
(https://doi.org/10.1007/s00498-023-00351-8), read in
[arXiv:2204.00676v1, §III-C, p. 10](https://arxiv.org/pdf/2204.00676v1#page=10), definition of
$s^+$ before Eq. (17). -/
@[expose] public noncomputable def upperSignVariations {n : ℕ} (x : Fin n → ℝ) : ℕ :=
  Finset.univ.sup fun b : Fin n → Bool ↦ lowerSignVariations fun i ↦
    if x i = 0 then (if b i then 1 else -1) else x i

end Matrix

namespace VariationDiminishing

section

open SignType

/- A nonzero vector has one more sign run than sign changes. Zeros may share a run
with adjacent coordinates, but each run contains a nonzero coordinate. -/
private theorem sign_runs {n : ℕ} (x : Fin n → ℝ) (hx : x ≠ 0) :
    let r := Matrix.lowerSignVariations x + 1
    ∃ (g : Fin n → Fin r) (c : ℝ), Monotone g ∧ (∀ j, ∃ i, g i = j ∧ x i ≠ 0) ∧
      (c = 1 ∨ c = -1) ∧ ∀ i, x i = |x i| * (c * (-1 : ℝ) ^ (g i).val) := by
  classical
  -- Remember the first nonzero sign: it determines the effect of prepending any nonzero `z`.
  have runs {m : ℕ} (v : Fin m → ℝ) (hv : v ≠ 0) :
      ∃ (b : ℝ) (g : Fin m → ℕ), b ≠ 0 ∧ Monotone g ∧
        (∀ i, g i ≤ (List.ofFn v).signVariations) ∧
        (∀ j ≤ (List.ofFn v).signVariations, ∃ i, g i = j ∧ v i ≠ 0) ∧
        (∀ i, v i = |v i| * ((sign b : ℝ) * (-1 : ℝ) ^ g i)) ∧
        ∀ z : ℝ, z ≠ 0 → (z :: List.ofFn v).signVariations =
          (List.ofFn v).signVariations + (if sign z = sign b then 0 else 1) := by
    induction m with
    | zero => exact (hv (Subsingleton.elim _ _)).elim
    | succ m ih =>
      let a := v 0
      let t : Fin m → ℝ := fun i ↦ v i.succ
      have hlist : List.ofFn v = a :: List.ofFn t := List.ofFn_succ
      by_cases ht : t = 0
      · have ha : a ≠ 0 := by
          intro h
          apply hv
          funext i
          exact Fin.cases h (fun j ↦ congrFun ht j) i
        have hzeros : List.ofFn t = List.replicate m 0 := by
          rw [ht]; exact List.ofFn_const m (0 : ℝ)
        have hk : (List.ofFn v).signVariations = 0 := by
          rw [hlist, hzeros, List.signVariations_cons_replicate_zero]
        refine ⟨a, fun _ ↦ 0, ha, monotone_const, fun _ ↦ Nat.zero_le _, ?_, ?_, ?_⟩
        · intro j hj
          exact ⟨0, show 0 = j by omega, ha⟩
        · intro i
          refine Fin.cases (by simp [a]) (fun j ↦ ?_) i
          have hz : v j.succ = 0 := congrFun ht j
          simp [hz]
        · intro z hz
          rw [hlist, List.signVariations_cons_cons_of_ne_zero _ hz ha]
      · obtain ⟨b, g, hb, hg, hbound, hhit, hrep, hprepend⟩ := ih t ht
        let b' := if a = 0 then b else a
        let d : ℕ := if sign b' = sign b then 0 else 1
        have hb' : b' ≠ 0 := by dsimp [b']; split <;> assumption
        have hk : (List.ofFn v).signVariations = (List.ofFn t).signVariations + d := by
          rw [hlist]
          by_cases ha : a = 0
          · simp [ha, d, b']
          · simpa [d, b', ha] using hprepend a ha
        have hsign : (sign b : ℝ) = (sign b' : ℝ) * (-1 : ℝ) ^ d := by
          by_cases he : sign b' = sign b
          · simp [d, he]
          · have ho := (sign_eq_sign_or_eq_neg hb' hb).resolve_left he
            rw [show d = 1 from ite_eq_right he, pow_one, ho, SignType.coe_neg]
            ring
        let f : Fin (m + 1) → ℕ := Fin.cons 0 fun i ↦ g i + d
        refine ⟨b', f, hb', ?_, ?_, ?_, ?_, ?_⟩
        · intro i j hij
          obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ
          · exact Nat.zero_le _
          obtain rfl | ⟨j, rfl⟩ := j.eq_zero_or_eq_succ
          · exact (not_le_of_gt i.succ_pos hij).elim
          · exact Nat.add_le_add_right (hg (Fin.succ_le_succ_iff.mp hij)) d
        · intro i
          refine Fin.cases (Nat.zero_le _) (fun j ↦ ?_) i
          change g j + d ≤ _
          rw [hk]
          exact Nat.add_le_add_right (hbound j) d
        · intro j hj
          by_cases hd : d ≤ j
          · obtain ⟨i, hi, hn⟩ := hhit (j - d) (by omega)
            exact ⟨i.succ, show g i + d = j by omega, hn⟩
          · have hd1 : d ≤ 1 := by dsimp [d]; split <;> omega
            have ha : a ≠ 0 := by
              intro ha
              simp [d, b', ha] at hd
            exact ⟨0, show 0 = j by omega, ha⟩
        · intro i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · change a = |a| * ((sign b' : ℝ) * (-1 : ℝ) ^ 0)
            by_cases ha : a = 0 <;> simp [b', ha]
          · change t j = |t j| * ((sign b' : ℝ) * (-1 : ℝ) ^ (g j + d))
            rw [Nat.add_comm, pow_add, ← mul_assoc (sign b' : ℝ), ← hsign]
            exact hrep j
        · intro z hz
          rw [hlist]
          by_cases ha : a = 0
          · simpa [b', ha] using hprepend z hz
          · simpa [b', ha] using
              List.signVariations_cons_cons_of_ne_zero (List.ofFn t) hz ha
  obtain ⟨b, g, hb, hg, hbound, hhit, hrep, _⟩ := runs x hx
  refine ⟨fun i ↦ ⟨g i, Nat.lt_succ_of_le (hbound i)⟩, (sign b : ℝ), hg, ?_, ?_, hrep⟩
  · intro j
    obtain ⟨i, hi, hn⟩ := hhit j.val (Nat.le_of_lt_succ j.isLt)
    exact ⟨i, Fin.ext hi, hn⟩
  · rcases lt_or_gt_of_ne hb with h | h <;> simp [h]

end

section

/- If the upper sign variation count is at least `r`, then `r + 1` increasing indices
have alternating weak signs, with either starting sign. -/
private theorem upper_witness {n r : ℕ} (hn : 0 < n) (y : Fin n → ℝ)
    (runs : ∀ (x : Fin n → ℝ), x ≠ 0 → let q := Matrix.lowerSignVariations x + 1;
      ∃ (g : Fin n → Fin q) (c : ℝ), Monotone g ∧ (∀ j, ∃ i, g i = j ∧ x i ≠ 0) ∧
        (c = 1 ∨ c = -1) ∧ ∀ i, x i = |x i| * (c * (-1 : ℝ) ^ (g i).val))
    (hr : r ≤ Matrix.upperSignVariations y) :
    ∃ (e : Fin (r + 1) → Fin n) (c : ℝ), StrictMono e ∧ (c = 1 ∨ c = -1) ∧
      ∀ i, 0 ≤ c * (-1 : ℝ) ^ i.val * y (e i) := by
  classical
  let fill (b : Fin n → Bool) (i : Fin n) : ℝ :=
    if y i = 0 then (if b i then 1 else -1) else y i
  obtain ⟨b, -, hb⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun b ↦ Matrix.lowerSignVariations (fill b))
  change Matrix.upperSignVariations y = Matrix.lowerSignVariations (fill b) at hb
  have hfill (i : Fin n) : fill b i ≠ 0 := by
    by_cases hi : y i = 0
    · cases hbi : b i <;> simp [fill, hi, hbi]
    · simp [fill, hi]
  have hx : fill b ≠ 0 := fun h ↦ hfill ⟨0, hn⟩ (congrFun h ⟨0, hn⟩)
  obtain ⟨g, c, hg, hfib, hc, hsign⟩ := runs (fill b) hx
  choose rep hrep using fun j ↦ (hfib j).imp fun _ h ↦ h.1
  have hsize : r + 1 ≤ Matrix.lowerSignVariations (fill b) + 1 :=
    Nat.succ_le_succ (hr.trans_eq hb)
  let e (i : Fin (r + 1)) := rep (Fin.castLE hsize i)
  have he (i : Fin (r + 1)) : g (e i) = Fin.castLE hsize i := hrep _
  refine ⟨e, c, ?_, hc, ?_⟩
  · intro i j hij
    by_contra! hji
    have h := hg hji
    rw [he, he] at h
    exact (not_le_of_gt hij) h
  · intro i
    by_cases hi : y (e i) = 0
    · simp [hi]
    have hy := hsign (e i)
    rw [he, show fill b (e i) = y (e i) by simp [fill, hi]] at hy
    let s := c * (-1 : ℝ) ^ i.val
    change y (e i) = |y (e i)| * s at hy
    have hs : s ^ 2 = 1 := by
      rcases hc with h | h <;> rcases neg_one_pow_eq_or ℝ i.val with hp | hp <;> norm_num [s, h, hp]
    calc
      0 ≤ |y (e i)| := abs_nonneg _
      _ = |y (e i)| * (s * s) := by rw [← sq, hs, mul_one]
      _ = s * y (e i) := by rw [mul_left_comm, ← hy]

end

section

open Matrix Set.powersetCard

variable {n r : ℕ}

/- The matrix that groups columns by `g`, with weight `w i` on the original column `i`. -/
private def weights (g : Fin n → Fin r) (w : Fin n → ℝ) : Matrix (Fin n) (Fin r) ℝ :=
  fun i j ↦ if g i = j then w i else 0

private theorem det_weights_of_section {g : Fin n → Fin r} (w : Fin n → ℝ)
    {d : Fin r → Fin n} (hd : ∀ i, g (d i) = i) :
    ((weights g w).submatrix d id).det = ∏ i, w (d i) := by
  have hdiag : (weights g w).submatrix d id = diagonal (w ∘ d) := by
    ext i j
    simp only [submatrix_apply, weights, id_eq, hd, diagonal_apply, Function.comp_apply]
  rw [hdiag, det_diagonal]
  rfl

private theorem det_weights_nonneg {g : Fin n → Fin r} (hg : Monotone g)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (d : Fin r ↪o Fin n) :
    0 ≤ ((weights g w).submatrix d id).det := by
  classical
  by_cases h : Function.Surjective (g ∘ d)
  · have hmono := (hg.comp d.monotone).strictMono_of_injective
      (Finite.injective_iff_surjective.mpr h)
    rw [det_weights_of_section w (fun i ↦ congrFun hmono.eq_id i)]
    exact Finset.prod_nonneg fun i _ ↦ hw (d i)
  · obtain ⟨j, hj⟩ := not_forall.mp h
    have hz : ((weights g w).submatrix d id).det = 0 :=
      det_eq_zero_of_column_eq_zero j fun i ↦ ite_eq_right (fun hij ↦ hj ⟨i, hij⟩)
    rw [hz]

/- Grouping columns in order preserves strict positivity of maximal minors when every group
contains a positive weight and the other weights are nonnegative. -/
private theorem grouped_minor_pos (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : MetaMathlibExt.Matrix.HasPositiveMinors A) (g : Fin n → Fin r) (hg : Monotone g)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hpos : ∀ j, ∃ i, g i = j ∧ 0 < w i)
    (f : Fin r → Fin n) (hf : StrictMono f) :
    0 < ((A * weights g w).submatrix f id).det := by
  classical
  change 0 < (A.submatrix f id * weights g w).det
  rw [det_mul_eq_sum_minors]
  apply Finset.sum_pos'
  · intro s _
    let d := ofFinEmbEquiv.symm s
    exact mul_nonneg (hA r f d hf d.strictMono).le (det_weights_nonneg hg hw d)
  · choose d hd hwd using hpos
    have hstrict : StrictMono d := by
      intro i j hij
      apply lt_of_not_ge
      intro hji
      exact hij.not_ge (by simpa only [hd] using hg hji)
    let e := OrderEmbedding.ofStrictMono d hstrict
    refine ⟨ofFinEmbEquiv e, Finset.mem_univ _, ?_⟩
    rw [Equiv.symm_apply_apply]
    exact mul_pos (hA r f d hf hstrict) (by
      change 0 < ((weights g w).submatrix d id).det
      rw [det_weights_of_section w hd]
      exact Finset.prod_pos fun i _ ↦ hwd i)

end

section

/- For a matrix with positive ordered maximal minors, a nonzero coefficient vector
cannot give weakly alternating values on any `r + 1` increasing rows. -/
private theorem no_weak_alternation {n r : ℕ} (B : Matrix (Fin n) (Fin r) ℝ) (z : Fin r → ℝ)
    (hz : z ≠ 0) (hB : ∀ f : Fin r → Fin n, StrictMono f → 0 < (B.submatrix f id).det)
    (e : Fin (r + 1) → Fin n) (he : StrictMono e) (c : ℝ) (hc : c = 1 ∨ c = -1) :
    ¬ ∀ i : Fin (r + 1), 0 ≤ c * (-1 : ℝ) ^ i.val * (B *ᵥ z) (e i) := by
  intro halt
  let A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
    Matrix.of fun i ↦ Fin.cons ((B *ᵥ z) (e i)) (B (e i))
  -- The first column is a combination of the others, with coefficients `z`.
  have hdet : A.det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨Fin.cons (-1) z, ?_, ?_⟩
    · intro h
      simpa using congrFun h 0
    · funext i
      simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  let d (i : Fin (r + 1)) := (B.submatrix (e ∘ i.succAbove) id).det
  have hd (i) : 0 < d i := hB _ (he.comp (Fin.strictMono_succAbove i))
  have hexp : (∑ i : Fin (r + 1), (-1 : ℝ) ^ i.val * (B *ᵥ z) (e i) * d i) = 0 := by
    rw [Matrix.det_succ_column_zero] at hdet
    exact hdet
  -- After multiplying the expansion by `c`, each summand is nonnegative.
  have hsum : (∑ i : Fin (r + 1), c * (-1 : ℝ) ^ i.val * (B *ᵥ z) (e i) * d i) = 0 := by
    simpa only [Finset.mul_sum, ← mul_assoc, mul_zero] using congrArg (c * ·) hexp
  have hc' : c ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
  have hzero (i : Fin (r + 1)) : (B *ᵥ z) (e i) = 0 := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
      mul_nonneg (halt j) (hd j).le)).mp hsum i (Finset.mem_univ i)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hi).resolve_right (hd i).ne')).resolve_left
      (mul_ne_zero hc' (pow_ne_zero _ (by norm_num)))
  -- Deleting the first row leaves a nonsingular square system annihilating `z`.
  apply (hB (e ∘ Fin.succ) (he.comp Fin.strictMono_succ)).ne'
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨z, hz, funext fun i ↦ hzero i.succ⟩

end

end VariationDiminishing

open VariationDiminishing in
/-- **Variation-diminishing inequality for strictly totally positive matrices.**
If $A$ is a real square matrix with every ordered minor strictly positive and $x$ is nonzero,
then $s^+(Ax)\le s^-(x)$. Thus even the most alternating signs assigned to the zeros of $Ax$
give no more sign changes than remain in $x$ after its zeros are deleted.

Source: E. Bar-Shalom, O. Dalin and M. Margaliot, *Compound matrices in systems and control
theory: a tutorial*, Math. Control Signals Systems 35 (2023), no. 3, 467–521
(https://doi.org/10.1007/s00498-023-00351-8), read in
[arXiv:2204.00676v1, §III-C, Thm. 2, Eq. (19), p. 10](https://arxiv.org/pdf/2204.00676v1#page=10).
The source states the inequality; the grouped-column and cofactor proof here is derived. -/
public theorem MetaMathlibExt.Matrix.HasPositiveMinors.variation_diminishing {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : MetaMathlibExt.Matrix.HasPositiveMinors A)
    (x : Fin n → ℝ) (hx : x ≠ 0) :
    Matrix.upperSignVariations (A *ᵥ x) ≤ Matrix.lowerSignVariations x := by
  classical
  have hn : 0 < n := by
    by_contra! hn
    have hz : n = 0 := by omega
    subst n
    exact hx (funext fun i ↦ i.elim0)
  let r := Matrix.lowerSignVariations x + 1
  obtain ⟨g, c, hg, hrep, hc, hsign⟩ := sign_runs x hx
  let w (i : Fin n) := |x i|
  let z (j : Fin r) := c * (-1 : ℝ) ^ j.val
  have hpos (j : Fin r) : ∃ i, g i = j ∧ 0 < w i := by
    obtain ⟨i, hi, hne⟩ := hrep j
    exact ⟨i, hi, abs_pos.mpr hne⟩
  have hwz : weights g w *ᵥ z = x := by
    funext i
    rw [hsign i]
    simp [Matrix.mulVec, dotProduct, weights, ite_mul, w, z]
  have hz : z ≠ 0 := by
    intro h
    exact hx (hwz.symm.trans (h ▸ Matrix.mulVec_zero _))
  by_contra! hlt
  obtain ⟨e, d, he, hd, hweak⟩ := upper_witness (r := r) hn (A *ᵥ x)
    (fun v hv ↦ sign_runs v hv) (by dsimp [r]; omega)
  apply no_weak_alternation (A * weights g w) z hz
    (grouped_minor_pos A hA g hg w (fun i ↦ abs_nonneg _) hpos) e he d hd
  simpa only [← Matrix.mulVec_mulVec, hwz] using hweak
