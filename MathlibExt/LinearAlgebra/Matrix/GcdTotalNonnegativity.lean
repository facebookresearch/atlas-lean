/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg
import MathlibExt.LinearAlgebra.Matrix.Compound
import Mathlib.Tactic.FieldSimp

/-!
# Total nonnegativity of ordered GCD matrices

Necessity uses a mixed two-by-two minor on each increasing triple of indices. Sufficiency
uses a Green matrix: first differences of its nondecreasing ratio give a nonnegative diagonal
factor between two staircase matrices. The staircase minors are nonnegative in every size,
and Cauchy–Binet then applies to every minor of the product.
-/

open Matrix Finset

namespace Matrix

/-- **GCD matrix of an ordered list of natural numbers.**

The real matrix in the given index order has entry $\gcd(x_i,x_j)$ in row $i$ and column $j$.

Source: D. Guillot and J. Wu, *Total nonnegativity of GCD matrices and kernels*, Linear Algebra
and its Applications 578 (2019), 446–461, [DOI](https://doi.org/10.1016/j.laa.2019.05.016),
read in [arXiv:1901.01947v1, Definition 1.1, p. 2](https://arxiv.org/pdf/1901.01947v1#page=2),
for positive integer lists. The entry formula is defined here for natural numbers; the
criterion below requires every entry of the list to be positive. -/
@[expose] public def gcdMatrix {n : ℕ} (x : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ Nat.gcd (x i) (x j)

namespace Gcd

private def Two {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (r c : Fin 2 → Fin n), StrictMono r → StrictMono c → 0 ≤ (A.submatrix r c).det

private def Exps {n : ℕ} (x : Fin n → ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → (Monotone fun i ↦ (x i).factorization p) ∨
    (Antitone fun i ↦ (x i).factorization p)

private def stepM (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ if j ≤ i then 1 else 0

private def green {n : ℕ} (a b : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ a (min i j) * b (max i j)

section

private theorem factorization_between_of_cross_le {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : b * a.gcd c ≤ a.gcd b * b.gcd c) (p : ℕ) :
    min (a.factorization p) (c.factorization p) ≤ b.factorization p ∧
      b.factorization p ≤ max (a.factorization p) (c.factorization p) := by
  have hab := Nat.gcd_pos_of_pos_left b ha
  have hbc := Nat.gcd_pos_of_pos_left c hb
  have hac := Nat.gcd_pos_of_pos_left c ha
  have lhs (q : ℕ) : (a.gcd b * b.gcd c).factorization q =
      min (a.factorization q) (b.factorization q) +
        min (b.factorization q) (c.factorization q) := by
    rw [Nat.factorization_mul hab.ne' hbc.ne', Nat.factorization_gcd ha.ne' hb.ne',
      Nat.factorization_gcd hb.ne' hc.ne']
    rfl
  have rhs (q : ℕ) : (b * a.gcd c).factorization q =
      b.factorization q + min (a.factorization q) (c.factorization q) := by
    rw [Nat.factorization_mul hb.ne' hac.ne', Nat.factorization_gcd ha.ne' hc.ne']
    rfl
  have hd : a.gcd b * b.gcd c ∣ b * a.gcd c := by
    apply (Nat.factorization_le_iff_dvd (Nat.mul_pos hab hbc).ne' (Nat.mul_pos hb hac).ne').mp
    intro q
    rw [lhs, rhs]
    omega
  have he := le_antisymm (Nat.le_of_dvd (Nat.mul_pos hb hac) hd) h
  have hp := congrArg (fun t : ℕ ↦ t.factorization p) he
  change (a.gcd b * b.gcd c).factorization p = (b * a.gcd c).factorization p at hp
  rw [lhs, rhs] at hp
  omega

/- Nonnegativity of the cross minor forces the middle prime exponent to lie between
those at the two endpoints, including when two indices coincide. -/
private theorem factorization_between_of_two {n : ℕ} {x : Fin n → ℕ} (hx : ∀ i, 0 < x i)
    (h : Two (gcdMatrix x)) (p : ℕ) {i j k : Fin n} (hij : i ≤ j) (hjk : j ≤ k) :
    min ((x i).factorization p) ((x k).factorization p) ≤ (x j).factorization p ∧
      (x j).factorization p ≤ max ((x i).factorization p) ((x k).factorization p) := by
  rcases hij.lt_or_eq with hij | rfl
  · rcases hjk.lt_or_eq with hjk | rfl
    · apply factorization_between_of_cross_le (hx i) (hx j) (hx k) _ p
      have hm := h ![i, j] ![j, k] (by simpa using hij) (by simpa using hjk)
      rw [Matrix.det_fin_two] at hm
      change 0 ≤ (↑((x i).gcd (x j)) : ℝ) * ↑((x j).gcd (x k)) -
        ↑((x i).gcd (x k)) * ↑((x j).gcd (x j)) at hm
      rw [Nat.gcd_self, mul_comm (↑((x i).gcd (x k)) : ℝ)] at hm
      exact_mod_cast sub_nonneg.mp hm
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
  · exact ⟨min_le_left _ _, le_max_left _ _⟩

end

section

private theorem monotone_or_antitone_of_between {n : ℕ} (hn : 0 < n) (f : Fin n → ℕ)
    (h : ∀ i j k, i ≤ j → j ≤ k → min (f i) (f k) ≤ f j ∧ f j ≤ max (f i) (f k)) :
    Monotone f ∨ Antitone f := by
  let l : Fin n := ⟨0, hn⟩
  let r : Fin n := ⟨n-1, by omega⟩
  have hl (i : Fin n) : l ≤ i := Nat.zero_le _
  have hr (i : Fin n) : i ≤ r := by change i.val ≤ n-1; omega
  rcases le_total (f l) (f r) with hinc | hdec
  · left
    intro i j hij
    have h₁ := (h l j r (hl j) (hr j)).1
    rw [min_eq_left hinc] at h₁
    simpa only [max_eq_right h₁] using (h l i j (hl i) hij).2
  · right
    intro i j hij
    have h₁ := (h l j r (hl j) (hr j)).2
    rw [max_eq_left hdec] at h₁
    simpa only [min_eq_right h₁] using (h l i j (hl i) hij).1

end

section

private theorem gcd_endpoint_relations {n : ℕ} {x : Fin n → ℕ} (hx : ∀ i, 0 < x i)
    (he : Exps x) {f i j l : Fin n} (hfi : f ≤ i) (hij : i ≤ j) (hjl : j ≤ l) :
    Nat.gcd (x i) (x l) ∣ Nat.gcd (x j) (x l) ∧
    Nat.gcd (x f) (x j) ∣ Nat.gcd (x f) (x i) ∧
    Nat.gcd (x i) (x j) * Nat.gcd (x f) (x l) = Nat.gcd (x i) (x l) * Nat.gcd (x f) (x j) := by
  let d (s t : Fin n) := Nat.gcd (x s) (x t)
  have hd (s t) : d s t ≠ 0 := (Nat.gcd_pos_of_pos_left _ (hx s)).ne'
  have hfac (s t p) :
      (d s t).factorization p = min ((x s).factorization p) ((x t).factorization p) := by
    dsimp only [d]
    rw [Nat.factorization_gcd (hx s).ne' (hx t).ne']
    rfl
  have hp (p : ℕ) (hp : p.Prime) :
      (d i l).factorization p ≤ (d j l).factorization p ∧
      (d f j).factorization p ≤ (d f i).factorization p ∧
      (d i j).factorization p + (d f l).factorization p =
        (d i l).factorization p + (d f j).factorization p := by
    simp only [hfac]
    rcases he p hp with hm | hm <;>
      have h₁ := hm hfi <;> have h₂ := hm hij <;> have h₃ := hm hjl <;>
      dsimp at h₁ h₂ h₃ <;> omega
  refine ⟨(Nat.factorization_prime_le_iff_dvd (hd i l) (hd j l)).mp (fun p h ↦ (hp p h).1),
    (Nat.factorization_prime_le_iff_dvd (hd f j) (hd f i)).mp (fun p h ↦ (hp p h).2.1), ?_⟩
  apply Nat.eq_of_factorization_eq (mul_ne_zero (hd i j) (hd f l)) (mul_ne_zero (hd i l) (hd f j))
  intro p
  by_cases h : p.Prime
  · simpa only [Nat.factorization_mul (hd i j) (hd f l), Nat.factorization_mul (hd i l) (hd f j),
      Finsupp.add_apply] using (hp p h).2.2
  · simp only [Nat.factorization_eq_zero_of_not_prime _ h]

/- A positive sequence whose prime exponents are each monotone or antitone has a gcd matrix
in Green form, with a positive nondecreasing first factor and a positive nonincreasing second. -/
private theorem exists_green_of_exps {n : ℕ} (x : Fin n → ℕ) (hx : ∀ i, 0 < x i) (he : Exps x) :
    ∃ a b : Fin n → ℝ, (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧ Monotone a ∧ Antitone b ∧
      gcdMatrix x = green a b := by
  cases n with
  | zero =>
    refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one,
      monotone_const, antitone_const, ?_⟩
    ext i
    exact i.elim0
  | succ n =>
    let d (s t : Fin (n + 1)) : ℝ := Nat.gcd (x s) (x t)
    have hd (s t) : 0 < d s t := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left (x t) (hx s))
    let a (i : Fin (n + 1)) := d i ⊤ / d ⊥ ⊤
    let b (i : Fin (n + 1)) := d ⊥ i
    have h {i j : Fin (n + 1)} (hij : i ≤ j) :=
      gcd_endpoint_relations hx he (bot_le : ⊥ ≤ i) hij (le_top : j ≤ ⊤)
    refine ⟨a, b, fun i ↦ div_pos (hd i ⊤) (hd ⊥ ⊤), fun i ↦ hd ⊥ i, ?_, ?_, ?_⟩
    · intro i j hij
      apply div_le_div_of_nonneg_right _ (hd ⊥ ⊤).le
      exact Nat.cast_le.mpr (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (hx j)) (h hij).1)
    · intro i j hij
      exact Nat.cast_le.mpr (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (hx ⊥)) (h hij).2.1)
    · have entry {i j : Fin (n + 1)} (hij : i ≤ j) : d i j = a i * b j := by
        change d i j = d i ⊤ / d ⊥ ⊤ * d ⊥ j
        rw [div_mul_eq_mul_div, eq_div_iff (hd ⊥ ⊤).ne']
        dsimp only [d]
        exact_mod_cast (h hij).2.2
      ext i j
      rcases le_total i j with hij | hji
      · simpa only [gcdMatrix, green, min_eq_left hij, max_eq_right hij] using entry hij
      · simpa only [gcdMatrix, green, min_eq_right hji, max_eq_left hji, d,
          Nat.gcd_comm (x j) (x i)]
          using entry hji

end

section

/- The lower triangular matrix of ones has nonnegative minors of every order. -/
private theorem stepM_isTotallyNonneg (n : ℕ) : (stepM n).IsTotallyNonneg := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro rows cols hr hc
    let A := (stepM n).submatrix rows cols
    change 0 ≤ A.det
    by_cases h : ∃ j : Fin k, cols j.succ ≤ rows 0
    · -- A one after the first column forces two identical all-one columns.
      obtain ⟨j, hj⟩ := h
      have heq (i : Fin (k + 1)) : A i j.succ = A i 0 := by
        have hj' := hj.trans (hr.monotone (Fin.zero_le i))
        have h0 := (hc.monotone (Fin.zero_le j.succ)).trans hj'
        simp [A, submatrix_apply, stepM, hj', h0]
      rw [det_zero_of_column_eq j.succ_ne_zero heq]
    · -- Only the leading entry can contribute to expansion along the first row.
      have hz (j : Fin k) : A 0 j.succ = 0 := by
        exact ite_eq_right (fun hj ↦ h ⟨j, hj⟩)
      rw [det_succ_row_zero, Fin.sum_univ_succ]
      simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero,
        pow_zero, one_mul]
      apply mul_nonneg
      · change 0 ≤ if cols 0 ≤ rows 0 then (1 : ℝ) else 0
        split <;> simp
      · exact ih (hr.comp (fun _ _ hlt ↦ Fin.succ_lt_succ_iff.mpr hlt))
          (hc.comp (fun _ _ hlt ↦ Fin.succ_lt_succ_iff.mpr hlt))

end

section

open Set.powersetCard

/- Products of totally nonnegative matrices are totally nonnegative by Cauchy–Binet. -/
private theorem tn_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsTotallyNonneg) (hB : B.IsTotallyNonneg) : (A * B).IsTotallyNonneg := by
  intro k rows cols hr hc
  let r := ofFinEmbEquiv (OrderEmbedding.ofStrictMono rows hr)
  let c := ofFinEmbEquiv (OrderEmbedding.ofStrictMono cols hc)
  suffices h : 0 ≤ Matrix.compound k (A * B) r c by
    simpa only [Matrix.compound_apply, r, c, Equiv.symm_apply_apply,
      OrderEmbedding.coe_ofStrictMono] using h
  rw [Matrix.compound_mul, Matrix.mul_apply]
  exact Finset.sum_nonneg fun s _ ↦ mul_nonneg
    (hA (ofFinEmbEquiv.symm r).strictMono (ofFinEmbEquiv.symm s).strictMono)
    (hB (ofFinEmbEquiv.symm s).strictMono (ofFinEmbEquiv.symm c).strictMono)

end

section

variable {n : ℕ}

/- The first entry, followed by successive differences. -/
private noncomputable def increment (t : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i.val = 0 then t i else t i - t ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩

private lemma increment_nonneg {t : Fin n → ℝ} (ht : 0 ≤ t) (hm : Monotone t) :
    0 ≤ increment t := by
  intro i
  unfold increment
  split
  · exact ht i
  · exact sub_nonneg.mpr (hm (show i.val - 1 ≤ i.val from Nat.sub_le _ _))

private lemma sum_Iic_increment (t : Fin n → ℝ) (i : Fin n) :
    ∑ k ∈ Iic i, increment t k = t i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.induction with
    | zero =>
      have h : Iic (0 : Fin (n + 1)) = {0} := by ext k; simp
      simp [h, increment]
    | succ i ih =>
      have h : Iic i.succ = insert i.succ (Iic i.castSucc) := by
        ext k
        simp only [mem_Iic, mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff, Fin.val_succ,
          Fin.val_castSucc]
        omega
      have hnot : i.succ ∉ Iic i.castSucc := by simp
      rw [h, sum_insert hnot, ih]
      simp only [increment, Fin.val_succ, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      exact sub_add_cancel (t i.succ) (t i.castSucc)

/- The two step factors keep just the increments in the common prefix of `i` and `j`. -/
private lemma step_increment_apply (t : Fin n → ℝ) (i j : Fin n) :
    (stepM n * diagonal (increment t) * (stepM n)ᵀ) i j = t (min i j) := by
  rw [Matrix.mul_apply]
  calc
    _ = ∑ k : Fin n, if k ∈ Iic (min i j) then increment t k else 0 := by
      apply sum_congr rfl
      intro k _
      by_cases hi : k ≤ i <;> by_cases hj : k ≤ j <;>
        simp [Matrix.mul_diagonal, Matrix.transpose_apply, stepM, le_min_iff, hi, hj]
    _ = t (min i j) := by rw [sum_ite_mem_eq, sum_Iic_increment]

private lemma green_factorization (a b : Fin n → ℝ) (hb : ∀ i, 0 < b i) :
    green a b = diagonal b * (stepM n * diagonal (increment (fun i ↦ a i / b i)) * (stepM n)ᵀ) *
      diagonal b := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, step_increment_apply]
  rcases le_total i j with h | h
  · simp only [green, min_eq_left h, max_eq_right h]
    field_simp [(hb i).ne']
  · simp only [green, min_eq_right h, max_eq_left h]
    field_simp [(hb j).ne']

/- Positive increasing/decreasing generators give a totally nonnegative Green matrix,
by factoring through nonnegative differences and the step matrix. -/
private theorem green_isTotallyNonneg {a b : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hma : Monotone a) (hmb : Antitone b) : (green a b).IsTotallyNonneg := by
  let t := fun i ↦ a i / b i
  have ht (i) : 0 < t i := div_pos (ha i) (hb i)
  have hm : Monotone t := fun _ j hij ↦ div_le_div₀ (ha j).le (hma hij) (hb j) (hmb hij)
  have hd := Matrix.IsTotallyNonneg.diagonal (increment_nonneg (fun i ↦ (ht i).le) hm)
  have hdiag : (diagonal b).IsTotallyNonneg := .diagonal (fun i ↦ (hb i).le)
  rw [green_factorization a b hb]
  have hstep := stepM_isTotallyNonneg n
  exact tn_mul (tn_mul hdiag (tn_mul (tn_mul hstep hd) hstep.transpose)) hdiag

end

/-- **Total nonnegativity of a GCD matrix is equivalent to monotonicity at each prime.**

Let $x_1,\ldots,x_n$ be positive integers in their given order, with $n\ge3$. All ordered
minors of the GCD matrix are nonnegative if and only if every ordered $2\times2$ minor is
nonnegative. This is also equivalent to the following: for each prime $p$, the sequence
$v_p(x_1),\ldots,v_p(x_n)$ is either nondecreasing or nonincreasing. The direction may
vary with $p$, and equal values are allowed. No monotonicity of the integers themselves is
assumed. The empty minor is one and all entries are positive.

Source: D. Guillot and J. Wu, *Total nonnegativity of GCD matrices and kernels*, Linear Algebra
and its Applications 578 (2019), 446–461, [DOI](https://doi.org/10.1016/j.laa.2019.05.016),
read in [arXiv:1901.01947v1](https://arxiv.org/pdf/1901.01947v1#page=3), Definition 1.4 and
Theorem 1.5 (1)–(2), p. 3, and Theorem 1.10, p. 4. -/
public theorem total_nonnegativity_iff {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℕ)
    (hx : ∀ i, 0 < x i) :
    ((gcdMatrix x).IsTotallyNonneg ↔ ∀ (r c : Fin 2 → Fin n),
      StrictMono r → StrictMono c → 0 ≤ ((gcdMatrix x).submatrix r c).det) ∧
    ((gcdMatrix x).IsTotallyNonneg ↔ ∀ p : ℕ, p.Prime →
      (Monotone fun i ↦ (x i).factorization p) ∨ (Antitone fun i ↦ (x i).factorization p)) := by
  have restrict : (gcdMatrix x).IsTotallyNonneg → Two (gcdMatrix x) :=
    fun h _ _ hr hc ↦ h hr hc
  have arithmetic (h : Two (gcdMatrix x)) : Exps x := by
    intro p _
    exact monotone_or_antitone_of_between (by omega) _
      (fun _ _ _ hij hjk ↦ factorization_between_of_two hx h p hij hjk)
  have allOrders (h : Exps x) : (gcdMatrix x).IsTotallyNonneg := by
    obtain ⟨a, b, ha, hb, hma, hmb, hm⟩ := exists_green_of_exps x hx h
    rw [hm]
    exact green_isTotallyNonneg ha hb hma hmb
  exact ⟨⟨restrict, allOrders ∘ arithmetic⟩, ⟨arithmetic ∘ restrict, allOrders⟩⟩

end Gcd

end Matrix
