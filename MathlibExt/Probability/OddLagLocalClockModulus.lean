/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic

/-!
# A local inverse bound from odd-lag returns

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
*Foundations and Trends in Theoretical Computer Science* 7 (2012), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan bounds contraction along regular walks. The
quantitative speed separation using one local observation is local.
-/

@[expose] public section

namespace MathlibExt.Probability.OddLagLocalClockModulus
open Matrix Finset

/-- **Local return reading after a common speed change.**
Starting at a named state, read the diagonal of the $k$th power of $I-sL$. Read
probabilistically, when $L$ is a symmetric graph Laplacian and this step matrix is
stochastic, this entry is the chance of returning in exactly $k$ ticks; the definition is
the matrix entry, and this reading is not proved here. The definition also applies to real
symmetric relaxation matrices outside the stochastic range.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
*Foundations and Trends in Theoretical Computer Science* 7 (2012), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan studies powers of random-walk matrices.
This site-specific speed assay is defined here. -/
noncomputable def reading {I : Type*} [Fintype I] [DecidableEq I] (L : Matrix I I ℝ)
    (i : I) (s : ℝ) (k : ℕ) := ((1-s•L)^k) i i

private theorem scalar (a b : ℝ) (h : b ≤ a) (m : ℕ) :
    (a-b)^(2*m+3) ≤ 2^(2*m+2)*(a^(2*m+3)-b^(2*m+3)) := by
  let k := 2*m+3
  have big : (1:ℝ)≤2^(2*m+2) := one_le_pow₀ (by norm_num)
  have odd : Odd k := ⟨m+1,by dsimp [k]; omega⟩
  have negpow (x : ℝ) : (-x)^k= -(x^k) := odd.neg_pow x
  change (a-b)^k≤_*(a^k-b^k)
  by_cases z : 0≤b
  · have p := pow_add_pow_le (sub_nonneg.mpr h) z (show k≠0 by dsimp [k]; omega)
    rw [sub_add_cancel] at p; exact le_trans (by linarith only [p])
      (le_mul_of_one_le_left (sub_nonneg.mpr ((odd.strictMono_pow.monotone) h)) big)
  · by_cases v : a≤0
    · have p := pow_add_pow_le (sub_nonneg.mpr h) (neg_nonneg.mpr v) (show k≠0 by dsimp [k]; omega)
      rw [show a-b+ -a= -b by ring,negpow,negpow] at p
      exact le_trans (by linarith only [p]) (le_mul_of_one_le_left
        (sub_nonneg.mpr ((odd.strictMono_pow.monotone) h)) big)
    · have p := add_pow_le (le_of_not_ge v) (neg_nonneg.mpr (le_of_not_ge z)) k
      rw [negpow] at p; simpa only [←sub_eq_add_neg,show k-1=2*m+2 by dsimp [k]] using p

/-- **One odd-lag return reading controls the speed gap at that site, even across sign changes.**
Let $L$ be a real positive semidefinite matrix on a finite state space and observe a
single site $i$. For every pair of common speeds $s≤t$, the decrease in its return
reading at odd lag $k=2m+3$ is at least $((t-s)L_{ii})^k/2^{k-1}$. Thus any site with
positive diagonal identifies the speed from that lag alone, and an error in a return
reading gives a quantitative limit on the speed ambiguity. The step matrices may have
negative eigenvalues. No common eigenvector weights need be supplied by the observer.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
*Foundations and Trends in Theoretical Computer Science* 7 (2012), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan bounds contraction for powers of a regular
walk. The reverse error bound for a local odd-lag speed assay is proved here. -/
theorem separation {I : Type*} [Fintype I] [DecidableEq I] (L : Matrix I I ℝ) (pos : L.PosSemidef)
    (i : I) (m : ℕ) (s t : ℝ) (st : s ≤ t) : ((t - s) * L i i) ^ (2 * m + 3) ≤
      2^(2*m+2)*(reading L i s (2*m+3)-reading L i t (2*m+3)) := by
  classical
  let V := pos.isHermitian.eigenvectorUnitary; let z := pos.isHermitian.eigenvalues
  let W := fun j ↦ ((V.val) i j)^2
  let F := Unitary.conjStarAlgAut ℝ (Matrix I I ℝ) V
  have form : L=F (diagonal z) := by
    simpa [F,V,z,Function.comp_def] using pos.isHermitian.spectral_theorem
  have diag (v : I → ℝ) : (F (diagonal v)) i i=∑ j,W j*v j := by
    dsimp only [F]; rw [Unitary.conjStarAlgAut_apply,Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
    apply sum_congr rfl; intro j _; change _*(star ((V.val) i j))=_; simp [W]; ring
  have wn : ∑ j,W j=1 := by
    have h := diag (fun _ ↦ 1)
    rw [diagonal_one,map_one,Matrix.one_apply_eq] at h
    simpa using h.symm
  have mean : L i i=∑ j,W j*z j := by conv_lhs => rw [form]; exact diag z
  have positive (j) : 0≤W j := sq_nonneg _
  have eig (j) : 0≤z j := pos.eigenvalues_nonneg j
  let k := 2*m+3
  have assay (r : ℝ) : reading L i r k=∑ j,W j*(1-r*z j)^k := by
    let v := fun j ↦ 1-r*z j
    have d : diagonal v=(1:Matrix I I ℝ)-r•diagonal z := by
      rw [←diagonal_smul,←diagonal_one,diagonal_sub]; rfl
    have tr : (1:Matrix I I ℝ)-r•L=F (diagonal v) := by rw [d,map_sub,map_one,map_smul]; rw [← form]
    dsimp only [reading]; rw [tr,←map_pow,diagonal_pow,diag]; rfl
  let gap := fun j ↦ (t-s)*z j
  have base : (t-s)*L i i=∑ j,W j*gap j := by
    rw [mean,mul_sum]; apply sum_congr rfl; intro j _; dsimp [gap]; ring
  have con := (convexOn_pow (𝕜 := ℝ) k).map_sum_le (t := univ) (w := W) (p := gap)
    (fun j _ ↦ positive j) wn (fun j _ ↦ mul_nonneg (sub_nonneg.mpr st) (eig j))
  have single (j) : gap j^k ≤ 2^(2*m+2)*((1-s*z j)^k-(1-t*z j)^k) := by
    have less : 1-t*z j ≤ 1-s*z j := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr st) (eig j)]
    have h := scalar (1-s*z j) (1-t*z j) less m
    rw [show 1-s*z j-(1-t*z j)=gap j by dsimp [gap]; ring] at h; exact h
  change _ ^k ≤ _*(reading L i s k-reading L i t k); rw [base,assay,assay]; apply le_trans con
  calc
    _ ≤ ∑ j,W j*(2^(2*m+2)*((1-s*z j)^k-(1-t*z j)^k)) :=
      sum_le_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (single j) (positive j))
    _ = _ := by rw [←sum_sub_distrib,mul_sum]; apply sum_congr rfl; intro _ _; ring

end MathlibExt.Probability.OddLagLocalClockModulus
