/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Harmonic.Bounds
public import MathlibExt.Combinatorics.SimpleGraph.SpectralExpander

/-!
# From finite rectangle discrepancy to arbitrary real signals

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Theorem 4.16, p. 91. The source states a dimension-independent asymptotic bound in the
discrepancy parameter. The finite inverse estimate here instead depends logarithmically on the
number of vertices and explicitly accounts for the diagonal. It is not the stronger source
theorem.
-/

public section

namespace MathlibExt.Combinatorics.LevelSetMixing

open Matrix Finset SpectralExpander

variable {V : Type*}

private abbrev H (n : ℕ) := (harmonic n : ℝ)
private lemma Hmono : Monotone H := by
  apply monotone_nat_of_le_succ; intro n; simp only [H, harmonic_succ, Rat.cast_add]
  apply le_add_of_nonneg_right; positivity
private lemma Hnn (n : ℕ) : 0 ≤ H n := by simpa [H] using Hmono (Nat.zero_le n)

-- On a nonnegative portion choose the smallest remaining coefficient: all k coefficients
-- above this level sum to at least k times it. Its squared contribution is at most c²/k.
private lemma peel (f : V → ℝ) {c : ℝ}
    (h : ∀ U : Finset V, ∑ i ∈ U, f i ≤ c * √(U.card : ℝ)) (S : Finset V)
    (pos : ∀ i ∈ S, 0 ≤ f i) : ∑ i ∈ S, f i ^ 2 ≤ c ^ 2 * H S.card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hn
    · simp [H]
    obtain ⟨i, hi, hmin⟩ := S.exists_min_image f hn
    let R := S.erase i
    have card : R.card + 1 = S.card := card_erase_add_one hi
    have large := (sum_le_sum (s := S) fun j hj ↦ hmin j hj).trans (h S)
    simp only [sum_const, nsmul_eq_mul] at large
    have hf : 0 ≤ f i := pos i hi
    have hn' : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hn)
    have small : f i ^ 2 ≤ c ^ 2 / S.card := by
      apply (le_div_iff₀ hn').mpr
      have sqr := pow_le_pow_left₀ (mul_nonneg hn'.le hf) large 2
      rw [mul_pow, mul_pow, Real.sq_sqrt hn'.le] at sqr
      apply (mul_le_mul_iff_right₀ hn').mp; nlinarith only [sqr]
    have left := ih R (erase_ssubset hi) (fun j hj ↦ pos j (mem_of_mem_erase hj))
    have hh : H S.card = H R.card + (S.card : ℝ)⁻¹ := by
      rw [← card]; simp [H, harmonic_succ]
    rw [← sum_erase_add S _ hi, hh]; dsimp [R] at left ⊢
    linarith only [left, small, show c ^ 2 / (S.card : ℝ) = c ^ 2 * (S.card : ℝ)⁻¹ by ring]

/-- **A cardinality-normalized subset bound controls the squared norm.**
For a real signal $f$ on a finite type of size $n$, suppose every subset sum has absolute
value at most $c\sqrt{|S|}$. Then $\sum_i f_i^2\le 2c^2 H_n$, where $H_n$ is
the harmonic number and $H_0=0$. Positive and negative coordinates are treated separately.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Theorem 4.16, p. 91, is a graph inverse-mixing theorem. This one-dimensional level estimate
with an explicit harmonic factor is proved here. -/
theorem subset_energy [Fintype V] (f : V → ℝ) {c : ℝ}
    (h : ∀ S : Finset V, |∑ i ∈ S, f i| ≤ c * √(S.card : ℝ)) :
    ∑ i, f i ^ 2 ≤ 2 * c ^ 2 * (harmonic (Fintype.card V) : ℝ) := by
  classical
  let P := univ.filter fun i ↦ 0 ≤ f i
  let Q := univ.filter fun i ↦ ¬0 ≤ f i
  have a := peel f (fun S ↦ (le_abs_self _).trans (h S)) P
    (fun i hi ↦ (mem_filter.mp hi).2)
  have b := peel (fun i ↦ -f i) (fun S ↦ by
    rw [sum_neg_distrib]; exact (neg_le_abs _).trans (h S)) Q
    (fun i hi ↦ neg_nonneg.mpr (le_of_not_ge (mem_filter.mp hi).2))
  simp only [neg_sq] at b
  have eq := sum_filter_add_sum_filter_not univ (fun i ↦ 0 ≤ f i) (fun i ↦ f i ^ 2)
  change (∑ i ∈ P, f i ^ 2) + (∑ i ∈ Q, f i ^ 2) = _ at eq
  rw [← eq]
  have up (S : Finset V) := mul_le_mul_of_nonneg_left (Hmono S.card_le_univ) (sq_nonneg c)
  change _ ≤ 2 * c ^ 2 * H (Fintype.card V)
  linarith only [a, b, up P, up Q]

/-- **Rectangle test for an unnormalized real matrix.**
Every pair of finite row and column sets has sum in absolute value at most
$δ\sqrt{|S|}\sqrt{|T|}$. In a square matrix the sets may coincide or overlap. For a regular
graph one applies this to its normalized walk matrix minus the uniform matrix, not to raw
edge multiplicities without rescaling.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Theorem 4.16, p. 91, tests disjoint sets of vertices. The all-rectangle predicate here is
stronger and also permits rectangular matrices. -/
@[expose] def Rectangles {W : Type*} (B : Matrix V W ℝ) (δ : ℝ) : Prop :=
  ∀ S T, |∑ i ∈ S, ∑ j ∈ T, B i j| ≤ δ * √(S.card : ℝ) * √(T.card : ℝ)

private lemma cs [Fintype V] (f g : V → ℝ) :
    |∑ i, f i * g i| ≤ √(∑ i, f i ^ 2) * √(∑ i, g i ^ 2) := by
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact sum_mul_sq_le_sq_mul_sq ..

private lemma lin_norm [Fintype V] (f : V → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ S : Finset V, |∑ i ∈ S, f i| ≤ c * √(S.card : ℝ)) :
    √(∑ i, f i ^ 2) ≤ c * √(2 * H (Fintype.card V)) := by
  have hn := Hnn (Fintype.card V)
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _), mul_pow, Real.sq_sqrt (by positivity)]
  have he := subset_energy f h
  change _ ≤ 2 * c ^ 2 * H (Fintype.card V) at he
  linarith only [he]

/-- **Signed bilinear mixing from arbitrary rectangles.**
Let $B$ be a real $m$-by-$n$ matrix on finite index types. If every rectangle satisfies the
bound with $δ\ge0$, then for arbitrary real row and column signals $x,y$ the absolute value
of $x^{\mathsf T}By$ is at most $2δ\sqrt{H_mH_n}\,\|x\|_2\|y\|_2$. No symmetry or zero-mean
hypothesis is needed when the rectangle condition is imposed on $B$ itself.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Theorem 4.16, p. 91, uses disjoint vertex sets and gives $O(θ\log(1/θ))$ for a regular
undirected graph. This is a different finite matrix bound, with an all-rectangle hypothesis and a
dimension logarithm rather than a discrepancy logarithm. -/
theorem bilinear {W : Type*} [Fintype V] [Fintype W] (B : Matrix V W ℝ) {δ : ℝ}
    (hd : 0 ≤ δ) (h : Rectangles B δ) (x : V → ℝ) (y : W → ℝ) :
    |x ⬝ᵥ (B *ᵥ y)| ≤ δ * √(2 * (harmonic (Fintype.card V) : ℝ)) *
      √(2 * (harmonic (Fintype.card W) : ℝ)) * √(∑ i, x i ^ 2) * √(∑ j, y j ^ 2) := by
  let b := B *ᵥ y
  let C := δ * √(2 * H (Fintype.card W)) * √(∑ j, y j ^ 2)
  have rect (S : Finset V) : |∑ i ∈ S, b i| ≤ C * √(S.card : ℝ) := by
    let g (j : W) := ∑ i ∈ S, B i j
    have hg (T : Finset W) : |∑ j ∈ T, g j| ≤ δ * √(S.card : ℝ) * √(T.card : ℝ) := by
      simpa only [g, sum_comm (s := T) (t := S)] using h S T
    have nrm := lin_norm g (mul_nonneg hd (Real.sqrt_nonneg _)) hg
    have eq : ∑ i ∈ S, b i = ∑ j, g j * y j := by
      simp only [b, mulVec, dotProduct, g, sum_mul]; rw [sum_comm]
    rw [eq]; calc
      _ ≤ _ := cs g y
      _ ≤ _ := mul_le_mul_of_nonneg_right nrm (Real.sqrt_nonneg _)
      _ = _ := by dsimp [C]; ring
  have hC : 0 ≤ C := by dsimp [C]; positivity
  calc
    _ ≤ _ := cs x b
    _ ≤ _ := mul_le_mul_of_nonneg_left (lin_norm b hC rect) (Real.sqrt_nonneg _)
    _ = _ := by dsimp [C]; ring

/-- **One logarithmic loss on centered signals of a square walk.**
Let $M$ be a real matrix on $n$ finite vertices, with $δ\ge0$. Assume all rectangle sums of
$M-J$ satisfy the discrepancy test, where every entry of $J$ is $1/n$. Then every real
mean-zero $y$ satisfies $\|My\|_2\le 2δ(1+\log n)\|y\|_2$. The bound does not presuppose
that the entries of $M$ are positive. For a regular graph take its normalized walk matrix.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Theorem 4.16, p. 91. Here the logarithm uses dimension and the rectangle hypothesis
includes overlap, unlike the book's disjoint-set hypothesis. -/
theorem centered_walk [Fintype V] (M : Matrix V V ℝ) {δ : ℝ} (hd : 0 ≤ δ)
    (h : Rectangles (M - Matrix.of (fun _ _ ↦ (Fintype.card V : ℝ)⁻¹)) δ) :
    IsSpectralBound M (2 * δ * (1 + Real.log (Fintype.card V))) := by
  intro y hy
  let B := M - Matrix.of (fun _ _ ↦ (Fintype.card V : ℝ)⁻¹)
  have eq : B *ᵥ y = M *ᵥ y := by
    dsimp only [B]; rw [Matrix.sub_mulVec]; ext i
    simp only [Pi.sub_apply, mulVec, dotProduct, of_apply, ← mul_sum, hy, mul_zero, sub_zero]
  let b := M *ᵥ y
  have hxy := bilinear B hd h b y
  rw [eq] at hxy
  change |b ⬝ᵥ b| ≤ _ at hxy
  have hn := Hnn (Fintype.card V)
  have norm (f : V → ℝ) : 0 ≤ f ⬝ᵥ f := sum_nonneg fun j _ ↦ mul_self_nonneg _
  rw [abs_of_nonneg (norm b)] at hxy
  simp only [dotProduct, ← sq] at hxy
  have factor : δ * √(2 * H (Fintype.card V)) * √(2 * H (Fintype.card V)) =
      2 * δ * H (Fintype.card V) := by rw [mul_assoc, Real.mul_self_sqrt (by positivity)]; ring
  rw [factor] at hxy
  have hlog := harmonic_le_one_add_log (Fintype.card V)
  have he (f : V → ℝ) : 0 ≤ ∑ i, f i ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  let C := 2 * δ * (1 + Real.log (Fintype.card V))
  have upper : 2 * δ * H (Fintype.card V) ≤ C := mul_le_mul_of_nonneg_left hlog (by positivity)
  have hr : √(∑ i, b i ^ 2) ≤ C * √(∑ i, y i ^ 2) := by
    rcases (he b).eq_or_lt with hz | hb
    · rw [← hz, Real.sqrt_zero]
      exact mul_nonneg ((by positivity : 0 ≤ 2 * δ * H _).trans upper) (Real.sqrt_nonneg _)
    apply (mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr hb)).mp
    rw [Real.mul_self_sqrt hb.le]
    have up := mul_le_mul_of_nonneg_right upper
      (mul_nonneg (Real.sqrt_nonneg (∑ i, b i ^ 2)) (Real.sqrt_nonneg (∑ i, y i ^ 2)))
    nlinarith only [hxy, up]
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 2
  rw [Real.sq_sqrt (he b), mul_pow, Real.sq_sqrt (he y)] at hh
  simpa only [dotProduct, ← sq] using hh

-- Exactly one of the four assignments of two distinct color bits selects the ordered pair.
private lemma quarter [Fintype V] [DecidableEq V] {i j : V} (hne : i ≠ j) (x : ℝ) :
    (4 : ℝ) * (∑ b : V → Bool, if b i = true ∧ b j = false then x else 0) =
      Fintype.card (V → Bool) * x := by
  classical
  let j' : {k : V // k ≠ i} := ⟨j, hne.symm⟩
  let e := (Equiv.piSplitAt i (fun _ ↦ Bool)).trans ((Equiv.refl Bool).prodCongr
    (Equiv.piSplitAt j' (fun _ ↦ Bool)))
  have a (p) : (e.symm p) i = p.1 := by simp [e, Equiv.piSplitAt_symm_apply]
  have b (p) : (e.symm p) j = p.2.1 := by simp [e, Equiv.piSplitAt_symm_apply, j', hne.symm]
  rw [Fintype.card_congr e, ← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, a, b, Fintype.sum_bool, Bool.false_eq_true,
    Bool.true_eq_false, and_false, false_and, true_and, ite_false, ite_true, sum_const,
    card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- **Disjoint tests recover all off-diagonal rectangles.**
For a finite square real matrix, assume every rectangle on disjoint vertex sets is bounded by
$δ\sqrt{|S||T|}$ with $δ\ge0$, and assume $|B_{ii}|\le η$ for each diagonal entry with
$η\ge0$. Then all rectangles satisfy the bound with parameter $4δ+η$. Randomly splitting
vertices into two colors detects every ordered off-diagonal entry one quarter of the time;
the diagonal needs separate control. No graph structure or symmetry is assumed here.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Theorem 4.16, p. 91, assumes disjointness for graphs. This finite all-matrix conversion is
proved here with a separate diagonal hypothesis, not attributed to the book. -/
theorem from_disjoint [Finite V] (B : Matrix V V ℝ) {δ η : ℝ} (hd : 0 ≤ δ) (he : 0 ≤ η)
    (test : ∀ S T : Finset V, Disjoint S T →
      |∑ i ∈ S, ∑ j ∈ T, B i j| ≤ δ * √(S.card : ℝ) * √(T.card : ℝ))
    (diagonal : ∀ i, |B i i| ≤ η) : Rectangles B (4 * δ + η) := by
  classical
  let := Fintype.ofFinite V
  intro S T
  let C (b : V → Bool) := ∑ i ∈ S, ∑ j ∈ T, if b i = true ∧ b j = false then B i j else 0
  let k := √(S.card : ℝ) * √(T.card : ℝ)
  have cut (b : V → Bool) : |C b| ≤ δ * k := by
    let A := S.filter fun i ↦ b i = true
    let F := T.filter fun j ↦ ¬b j = true
    have e : C b = ∑ i ∈ A, ∑ j ∈ F, B i j := by
      simp only [C, A, F, sum_filter]; apply sum_congr rfl; intro i _
      cases b i <;> simp
    rw [e]; apply (test A F (disjoint_filter_filter_not ..)).trans
    rw [← mul_assoc]; gcongr <;> exact filter_subset ..
  let off := ∑ i ∈ S, ∑ j ∈ T, if i = j then 0 else B i j
  let L : ℝ := Fintype.card (V → Bool)
  have coeff (i j : V) : 4 * (∑ b : V → Bool, if b i = true ∧ b j = false then B i j else 0) =
      L * (if i = j then 0 else B i j) := by
    by_cases h : i = j
    · subst j; simp
    · simpa [h, L] using quarter h (B i j)
  have avg : 4 * (∑ b, C b) = L * off := by
    simp only [C, off, mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro i _
    rw [sum_comm]; apply sum_congr rfl; intro j _; simpa [mul_sum] using coeff i j
  have hp : 0 < L := by dsimp [L]; positivity
  have ho : |off| ≤ 4 * δ * k := by
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [← abs_of_pos hp, ← abs_mul, ← avg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hh := (abs_sum_le_sum_abs C univ).trans (sum_le_sum (s := univ) fun b _ ↦ cut b)
    simp only [sum_const, card_univ, nsmul_eq_mul] at hh
    change |∑ b, C b| ≤ L * (δ * k) at hh
    rw [abs_of_pos hp]; linarith only [mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 4)]
  let U := S ∩ T
  have decomp : (∑ i ∈ S, ∑ j ∈ T, B i j) = off + ∑ i ∈ U, B i i := by
    have split i j : B i j = (if i = j then 0 else B i j) + (if i = j then B i j else 0) := by
      split <;> simp_all
    conv_lhs => enter [2, i, 2, j]; rw [split]
    simp only [sum_add_distrib, sum_ite_eq, sum_ite_mem, U, off]
  have hsmall : (U.card : ℝ) ≤ k := by
    have hS : (U.card : ℝ) ≤ S.card := Nat.cast_le.mpr (card_le_card inter_subset_left)
    have hT : (U.card : ℝ) ≤ T.card := Nat.cast_le.mpr (card_le_card inter_subset_right)
    rw [show k = √((S.card : ℝ) * T.card) by rw [Real.sqrt_mul (by positivity)]]
    apply Real.le_sqrt_of_sq_le; rw [sq]; gcongr
  have dsum := (abs_sum_le_sum_abs (fun i ↦ B i i) U).trans
    (sum_le_sum (s := U) fun i _ ↦ diagonal i)
  simp only [sum_const, nsmul_eq_mul] at dsum
  rw [decomp]; apply (abs_add_le ..).trans
  change _ ≤ (4 * δ + η) * √(S.card : ℝ) * √(T.card : ℝ)
  calc _ ≤ 4 * δ * k + η * k := by linarith only [ho, dsum, mul_le_mul_of_nonneg_left hsmall he]
       _ = _ := by dsimp [k]; ring

/-- **Disjoint-set inverse mixing for a regular simple graph.**
Let a finite nonempty undirected simple graph on $N$ vertices be $d$-regular with $d>0$
and decidable adjacency. Assume for all disjoint $S,T$ that the directed incidence count
from $S$ to $T$, divided by $d$, differs from $|S||T|/N$ by at most $θ\sqrt{|S||T|}$,
where $θ\ge0$. On real centered vectors the normalized walk has norm at most
$2(4θ+1/N)(1+\log N)$. The $1/N$ term bounds the diagonal of the centered loopless walk.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Theorem 4.16, p. 91, uses densities and disjoint sets and gives $O(θ\log(1/θ))$. The finite
bound here has a dimension logarithm and a diagonal term; it is not a proof of that
dimension-independent rate. -/
theorem simple_disjoint [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hr : G.IsRegularOfDegree d) (hd : 0 < d) {θ : ℝ} (ht : 0 ≤ θ)
    (test : ∀ S T : Finset V, Disjoint S T →
      |(∑ i ∈ S, ∑ j ∈ T, G.adjMatrix ℝ i j) / d - (S.card : ℝ) * T.card / Fintype.card V| ≤
        θ * √(S.card : ℝ) * √(T.card : ℝ)) :
    IsSpectralExpander G d
      (2 * (4 * θ + (Fintype.card V : ℝ)⁻¹) * (1 + Real.log (Fintype.card V))) := by
  classical
  let n : ℝ := Fintype.card V
  let M := (d : ℝ)⁻¹ • G.adjMatrix ℝ
  let B := M - Matrix.of (fun _ _ ↦ n⁻¹)
  have Hdis (S T : Finset V) (hh : Disjoint S T) :
      |∑ i ∈ S, ∑ j ∈ T, B i j| ≤ θ * √(S.card : ℝ) * √(T.card : ℝ) := by
    convert test S T hh using 2
    simp only [B, M, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, of_apply, sum_sub_distrib,
      sum_const, nsmul_eq_mul, ← mul_sum]; dsimp [n]; ring
  have diag (i : V) : |B i i| ≤ n⁻¹ := by
    simp [B, M, SimpleGraph.adjMatrix_apply, abs_of_nonneg (by positivity : 0 ≤ n⁻¹)]
  have hθ : 0 ≤ 4 * θ + n⁻¹ := by dsimp [n]; positivity
  have hspec := centered_walk M hθ (from_disjoint B ht (by dsimp [n]; positivity) Hdis diag)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have lognn := Real.log_natCast_nonneg (Fintype.card V)
  refine ⟨hr, by positivity, fun y hy ↦ ?_⟩
  have b := hspec y hy
  simp only [M, smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul] at b
  change _ ≤ ((d : ℝ) * (2 * (4 * θ + n⁻¹) * (1 + Real.log (Fintype.card V)))) ^ 2 * _
  field_simp at b; simp only [one_div] at b; convert b using 1; ring

end MathlibExt.Combinatorics.LevelSetMixing
