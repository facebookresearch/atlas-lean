/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Sharp conversion between atom caps and statistical distance for a pair law

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.4 and footnote 3, pp. 74–75. Vadhan compares relative atom error and statistical
distance up to an alphabet-size factor. The exact envelope, equality condition and reverse bound
here are derived with the additional assumption of exactly uniform marginals; the realization
permits nonuniform seed weights.
-/

@[expose] public section
namespace InformationTheory.CappedPairDiscrepancy
open Finset
variable {I : Type*} [Fintype I]

/-- **Pair table in units of uniform atom mass.** On a finite alphabet of size $n$, assume
nonnegative entries and every row and column summing to $n$. When $n>0$ the corresponding
probabilities are obtained by dividing by $n^2$, so both marginal laws are uniform. An
upper bound $1+e$ on entries is then a relative pointwise error bound against independence.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.4 and footnote 3, pp. 74–75, discuss two notions of approximate pairwise
independence. Here uniform single-coordinate marginals are imposed explicitly. -/
structure Balanced (w : I → I → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ w i j
  rows : ∀ i, ∑ j, w i j = Fintype.card I
  cols : ∀ j, ∑ i, w i j = Fintype.card I

/-- **Positive excess of one row.** Sum the entrywise excess above one, counting deficits
as zero. For a row indexed by a finite alphabet and summing to its alphabet size, this is
also half its absolute deviation from the all-ones row.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.4, p. 74, compares pointwise and statistical error. The row decomposition for
scaled tables is defined here. -/
def excess (u : I → ℝ) : ℝ := ∑ j, max (u j - 1) 0

/-- **Total variation from independent uniform outputs.** For a finite alphabet of size
$n>0$, divide the total positive excess of a balanced table by $n^2$. The resulting quantity
is the largest discrepancy on any event of ordered output pairs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.4, footnote 3, p. 74, describes the statistical-distance definition. This scaling
convention is used here. -/
noncomputable def distance (w : I → I → ℝ) : ℝ := (∑ i, excess (w i)) / (Fintype.card I : ℝ)^2

/-- **Envelope indexed by an integer.** With $n$ columns and atom cap $1+e$, a row having
$k$ entries above one can have at most the smaller of $ke$ and $n-k$ units of positive excess.
The subtraction in the formula is real; the bound is applied only for $0\le k\le n$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.4, p. 74, motivates a comparison of definitions. This finite piecewise-linear
envelope is defined here. -/
def envelope (n k : ℕ) (e : ℝ) := min ((k:ℝ) * e) ((n:ℝ) - k)

private lemma gap_eq (u : I → ℝ) : excess u = ∑ j ∈ univ.filter (fun j ↦ 1 < u j), (u j-1) := by
  rw [excess, sum_filter]; apply sum_congr rfl; intro j _
  split_ifs with h
  · exact max_eq_left (by linarith)
  · exact max_eq_right (by linarith)

private lemma row_bound {u : I → ℝ} {e : ℝ} (nn : ∀ j, 0 ≤ u j)
    (total : ∑ j, u j = Fintype.card I) (cap : ∀ j, u j ≤ 1 + e) :
    ∃ k ≤ Fintype.card I, excess u ≤ envelope (Fintype.card I) k e := by
  classical
  let S := univ.filter fun j ↦ 1 < u j
  refine ⟨S.card,card_le_univ _,?_⟩
  rw [gap_eq]; change (∑ j ∈ S, (u j-1)) ≤ _; apply le_min
  · calc _ ≤ ∑ _j ∈ S, e := sum_le_sum fun j _ ↦ by linarith [cap j]
         _ = _ := by simp
  · have h := sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun j _ _ ↦ nn j)
    rw [sum_sub_distrib]; simp only [sum_const,nsmul_eq_mul,mul_one]; linarith

private lemma row_attain {k : ℕ} (hk : k ≤ Fintype.card I) {e : ℝ} (he : 0 ≤ e) :
    ∃ u : I → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1+e) ∧ (∑ i, u i) = Fintype.card I ∧
      excess u = envelope (Fintype.card I) k e := by
  classical
  let n := Fintype.card I
  let z := envelope n k e
  obtain ⟨S,_,hc⟩ := exists_subset_card_eq (s := (univ : Finset I)) (by simpa using hk)
  have hn : 0 ≤ z := le_min (by positivity) (sub_nonneg.mpr (by exact_mod_cast hk))
  have hL : z ≤ (k:ℝ)*e := min_le_left ..
  have hR : z ≤ (n:ℝ)-k := min_le_right ..
  by_cases zero : z = 0
  · exact ⟨fun _ ↦ 1,fun _ ↦ ⟨by norm_num,by linarith⟩,by simp,by
      change excess (fun _ : I ↦ 1) = z; simp [excess,zero]⟩
  have kp : 0 < (k:ℝ) := by
    by_contra! h
    have : (k:ℝ) = 0 := le_antisymm h (by positivity)
    rw [this,zero_mul] at hL; exact zero (le_antisymm hL hn)
  have np : 0 < (n:ℝ)-k := by linarith [lt_of_le_of_ne hn (Ne.symm zero)]
  let u (i : I) := if i ∈ S then 1+z/k else 1-z/((n:ℝ)-k)
  have hk' : z/k ≤ e := (div_le_iff₀ kp).mpr (by linarith)
  have hn' : z/((n:ℝ)-k) ≤ 1 := (div_le_one np).mpr hR
  have inSum (a b : ℝ) : (∑ i, if i ∈ S then a else b) = k*a+((n:ℝ)-k)*b := by
    rw [← S.sum_add_sum_compl (fun i ↦ if i ∈ S then a else b)]
    have left : (∑ i ∈ S, if i ∈ S then a else b) = ∑ _i ∈ S, a :=
      sum_congr rfl (fun i hi ↦ ite_eq_left hi)
    have right : (∑ i ∈ Sᶜ, if i ∈ S then a else b) = ∑ _i ∈ Sᶜ, b :=
      sum_congr rfl (fun i hi ↦ ite_eq_right (mem_compl.mp hi))
    rw [left,right]; simp [card_compl,hc,Nat.cast_sub hk,n]
  refine ⟨u,?_,?_,?_⟩
  · intro i; dsimp [u]; split_ifs
    · exact ⟨by positivity [hn],by linarith⟩
    · constructor <;> linarith [div_nonneg hn np.le]
  · dsimp [u]; rw [inSum]; field_simp; ring
  · have H (i : I) : max (u i-1) 0 = if i ∈ S then z/k else 0 := by
      dsimp [u]; split_ifs
      · rw [add_sub_cancel_left, max_eq_left (div_nonneg hn kp.le)]
      · apply max_eq_right; linarith [div_nonneg hn np.le]
    simp only [excess,H,inSum,mul_zero,add_zero,mul_div_cancel₀ _ kp.ne']; rfl

/-- **Sharp forward conversion even with uniform marginals.** Let the common output alphabet
be a finite additive group of size $n$. Among all balanced pair tables capped by $1+e$,
where $e\ge0$, the maximum statistical distance from independent uniform outputs is exactly
$\max_{0\le k\le n}\min(ke,n-k)/n$. A translate of one extremal row in each row attains it.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.4 and footnote 3, pp. 74–75, compare the two error notions up to factors. The
exact optimum for tables with uniform marginals is proved here. -/
theorem sharp [AddGroup I] (e : ℝ) (he : 0 ≤ e) :
    let n := Fintype.card I
    ∃ k ≤ n, (∀ j ≤ n, envelope n j e ≤ envelope n k e) ∧
      (∀ w : I → I → ℝ, Balanced w → (∀ i j, w i j ≤ 1+e) → distance w ≤ envelope n k e / n) ∧
      ∃ w : I → I → ℝ, Balanced w ∧ (∀ i j, w i j ≤ 1+e) ∧ distance w = envelope n k e / n := by
  classical
  intro n
  obtain ⟨k,hk,best⟩ := (range (n+1)).exists_max_image (fun j ↦ envelope n j e) ⟨0,by simp⟩
  have kn : k ≤ n := by simpa using hk
  have best' j (hj : j ≤ n) : envelope n j e ≤ envelope n k e := best j (mem_range.mpr (by omega))
  have pos : (0:ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨k,kn,best',?_,?_⟩
  · intro w hw cap
    have h (i : I) : excess (w i) ≤ envelope n k e := by
      obtain ⟨j,hj,b⟩ := row_bound (hw.nonneg i) (hw.rows i) (cap i); exact b.trans (best' _ hj)
    have hsum := sum_le_sum (s := univ) (fun i _ ↦ h i)
    simp only [sum_const,card_univ,nsmul_eq_mul] at hsum
    dsimp [distance]; change _ / ((n:ℝ)^2) ≤ _
    apply (div_le_div_iff₀ (sq_pos_of_pos pos) pos).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hsum pos.le]
  · obtain ⟨u,hc,hu,hu'⟩ := row_attain (I := I) kn he
    let w (i j : I) := u (j-i)
    have rsum (i : I) (f : I → ℝ) : (∑ j, f (j-i)) = ∑ j, f j := (Equiv.subRight i).sum_comp f
    have csum (j : I) (f : I → ℝ) : (∑ i, f (j-i)) = ∑ i, f i := (Equiv.subLeft j).sum_comp f
    refine ⟨w,⟨fun i j ↦ (hc _).1,fun i ↦ (rsum i u).trans hu,fun j ↦ (csum j u).trans hu⟩,
      fun i j ↦ (hc _).2,?_⟩
    have E (i : I) : excess (w i) = envelope n k e :=
      (rsum i (fun j ↦ max (u j-1) 0)).trans hu'
    simp only [distance,E,sum_const,card_univ,nsmul_eq_mul]; change n*_ / (n:ℝ)^2 = _
    field_simp


private lemma deviations (u : I → ℝ) (h : ∑ j, u j = Fintype.card I) :
    (∑ j, max (1-u j) 0) = excess u ∧ (∑ j, |u j-1|) = 2*excess u := by
  have P (i : I) : max (u i-1) 0 - max (1-u i) 0 = u i-1 := by
    rcases le_total (u i) 1 with le | le
    · rw [max_eq_right (sub_nonpos.mpr le),max_eq_left (sub_nonneg.mpr le)]; ring
    · rw [max_eq_left (sub_nonneg.mpr le),max_eq_right (sub_nonpos.mpr le)]; ring
  have Q (i : I) : |u i-1| = max (u i-1) 0 + max (1-u i) 0 := by
    rcases le_total (u i) 1 with le | le
    · rw [abs_of_nonpos (sub_nonpos.mpr le),max_eq_right (sub_nonpos.mpr le),
        max_eq_left (sub_nonneg.mpr le)]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr le),max_eq_left (sub_nonneg.mpr le),
        max_eq_right (sub_nonpos.mpr le),add_zero]
  have Hp := sum_congr (s₁ := univ) rfl (fun i _ ↦ P i)
  simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,h,sub_self] at Hp
  have E : (∑ j, max (1-u j) 0) = excess u := (sub_eq_zero.mp Hp).symm
  refine ⟨E,?_⟩; simp_rw [Q]; rw [sum_add_distrib,E]; dsimp only [excess]; ring

/-- **The two-sided event discrepancy of a balanced pair.** On a finite nonempty alphabet of
size $n$, for every event in the pair space the absolute difference between its scaled
observed mass and its mass under independence is bounded by $n^2$ times the distance. One
event attains the positive discrepancy. The same distance is half the normalized absolute
entrywise deviation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.4, p. 74, uses statistical difference as an alternative pairwise criterion. These
event and absolute-deviation formulas in scaled coordinates are supplied here. -/
theorem event [Nonempty I] (w : I → I → ℝ) (hw : Balanced w) :
    let n := (Fintype.card I : ℝ)
    let val (S : Finset (I × I)) := ∑ k ∈ S, (w k.1 k.2 - 1)
    (∀ S, |val S| ≤ n^2*distance w) ∧ (∃ S, val S = n^2*distance w) ∧
      (∑ k : I × I, |w k.1 k.2 - 1|) = 2 * (n^2*distance w) := by
  classical
  intro n val
  have H : n^2*distance w = ∑ i, excess (w i) := by dsimp [n,distance]; field_simp
  rw [H]; have pos : (∑ k : I × I, max (w k.1 k.2 - 1) 0) = ∑ i, excess (w i) := by
    rw [Fintype.sum_prod_type]; rfl
  have neg : (∑ k : I × I, max (1-w k.1 k.2) 0) = ∑ i, excess (w i) := by
    rw [Fintype.sum_prod_type]; exact sum_congr rfl (fun i _ ↦ (deviations _ (hw.rows i)).1)
  have bound (f : I × I → ℝ) (S : Finset (I × I)) : (∑ k ∈ S, f k) ≤ ∑ k, max (f k) 0 := by
    apply (sum_le_sum fun k _ ↦ le_max_left (f k) 0).trans
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ ↦ le_max_right _ _
  constructor
  · intro S; apply abs_le.mpr; constructor
    · have B := (bound (fun k ↦ 1-w k.1 k.2) S).trans_eq neg
      dsimp only [val]; rw [sum_sub_distrib] at B ⊢; linarith
    · exact (bound _ S).trans_eq pos
  constructor
  · refine ⟨univ.filter fun k ↦ 1 < w k.1 k.2,?_⟩
    dsimp [val]; rw [sum_filter,← pos]; apply sum_congr rfl; intro k _
    by_cases h : 1 < w k.1 k.2 <;> simp [h,max_def]
  · rw [Fintype.sum_prod_type, mul_sum]
    exact sum_congr rfl (fun i _ ↦ (deviations _ (hw.rows i)).2)

/-- **An exceptional pair forces discrepancies elsewhere.** For a table on a nonempty finite
alphabet of size $n$, with both marginals uniform, an atom whose scaled mass differs from one
by $d$ forces total variation at least $2d/n^2$. In particular the reverse conversion from
statistical error to relative atom error costs at most $n^2/2$ on this class, not $n^2$.
Both positive and negative deviations obey the same bound.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.4, footnote 3, p. 74, describes a factor depending on the alphabet. The improved
factor with two exactly uniform marginals is proved here. -/
theorem isolated_atom [Nonempty I] (w : I → I → ℝ) (hw : Balanced w) (a b : I) :
    2 * |w a b-1| ≤ (Fintype.card I : ℝ)^2 * distance w := by
  classical
  have H : (Fintype.card I : ℝ)^2 * distance w = ∑ i, excess (w i) := by
    dsimp [distance]; field_simp
  rw [H]
  have E (i) : |w i b-1| ≤ excess (w i) := by
    have P := (single_le_sum (s := univ) (f := fun j ↦ max (w i j-1) 0)
      (fun j _ ↦ le_max_right _ _) (mem_univ b))
    have Q := (single_le_sum (s := univ) (f := fun j ↦ max (1-w i j) 0)
      (fun j _ ↦ le_max_right _ _) (mem_univ b)).trans_eq (deviations _ (hw.rows i)).1
    exact abs_le.mpr ⟨by linarith [(le_max_left (1-w i b) 0).trans Q],
      (le_max_left _ _).trans P⟩
  let v i := w i b-1
  have zero : ∑ i, v i = 0 := by simp [v,sum_sub_distrib,hw.cols]
  have sum := sum_erase_add (univ : Finset I) (v) (mem_univ a)
  rw [zero] at sum
  have part : ∑ i ∈ univ.erase a, v i = -(v a) := by linarith
  have other := abs_sum_le_sum_abs (s := (univ : Finset I).erase a) v
  rw [part,abs_neg] at other
  have oth := other.trans (sum_le_sum (fun i _ ↦ E i))
  have all := sum_erase_add (univ : Finset I) (fun i ↦ excess (w i)) (mem_univ a)
  dsimp only [v] at oth; linarith [E a]


/-- **Continuous envelope and its exact integer equality condition.** With $n$ output
letters, parameter $e>0$ and integer $0\le k\le n$, the forward envelope is at most
$ne/(1+e)$. Equality holds precisely when $k(1+e)=n$. If this equation has no integral
solution, the sharp discrete distance at positive alphabet size is strictly smaller
than $e/(1+e)$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.4 and footnote 3, p. 74, compare the errors in two different definitions. The
integer equality condition of this bound is proved here. -/
theorem continuous (n k : ℕ) {e : ℝ} (he : 0 < e) :
    envelope n k e ≤ (n:ℝ)*e/(1+e) ∧
    (envelope n k e = (n:ℝ)*e/(1+e) ↔ (k:ℝ)*(1+e) = n) := by
  have hp : 0 < 1+e := by linarith
  rcases le_total ((k:ℝ)*e) ((n:ℝ)-k) with h | h
  · rw [envelope,min_eq_left h]; constructor
    · apply (le_div_iff₀ hp).mpr; nlinarith only [mul_le_mul_of_nonneg_right h he.le]
    · rw [eq_div_iff hp.ne']; constructor
      · intro H; apply mul_right_cancel₀ he.ne'; nlinarith only [H]
      · intro H; nlinarith only [congrArg (fun x : ℝ ↦ x*e) H]
  · rw [envelope,min_eq_right h]; constructor
    · apply (le_div_iff₀ hp).mpr; nlinarith only [h]
    · rw [eq_div_iff hp.ne']; constructor <;> intro H <;> nlinarith only [H]

/-- **A two-input family realizing a balanced table.** With a finite nonempty output alphabet
of size $n$ and a nonnegative table with all margins $n$, draw an ordered pair with atom
weights $w_{ij}/n^2$. Use its two entries as the values at the two Boolean inputs. These seed
weights sum to one, each coordinate has the uniform law, and the joint event of any ordered
output pair has exactly the prescribed probability. The seed law need not be uniform.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.4, pp. 74–75, formulates a condition on a uniformly chosen function. This
realization uses arbitrary finite seed weights and two input symbols only. -/
theorem realize [Nonempty I] [DecidableEq I] (w : I → I → ℝ) (hw : Balanced w) :
    let n := (Fintype.card I : ℝ)
    let mu (s : I × I) := w s.1 s.2 / n^2
    let H (s : I × I) (i : Bool) := if i then s.2 else s.1
    (∀ s, 0 ≤ mu s) ∧ (∑ s, mu s) = 1 ∧
      (∀ i a, (∑ s, if H s i = a then mu s else 0) = 1/n) ∧
      (∀ a b, (∑ s, if H s false = a ∧ H s true = b then mu s else 0) = w a b / n^2) := by
  intro n mu H
  have pos : n ≠ 0 := by dsimp [n]; positivity
  refine ⟨fun s ↦ div_nonneg (hw.nonneg ..) (sq_nonneg _),?_,?_,?_⟩
  · simp only [mu,Fintype.sum_prod_type,← sum_div,hw.rows,sum_const,card_univ,nsmul_eq_mul]
    dsimp [n]; field_simp
  · intro i a; cases i
    · simp only [H,Bool.false_eq_true,ite_false,mu,Fintype.sum_prod_type]
      simp [div_eq_mul_inv, ← sum_mul, hw.rows, n]; field_simp
    · simp only [H,ite_true,mu,Fintype.sum_prod_type]; simp [← sum_div,hw.cols,n]; field_simp
  · intro a b; simp [H,mu,Fintype.sum_prod_type,ite_and]

end InformationTheory.CappedPairDiscrepancy
