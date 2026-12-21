/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

/-!
# Entrance and inspection survival as an escape-rate test

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, Foundations and Trends in Theoretical Computer Science 7(1–3),
§4.2, Theorem 4.17, p. 93. Vadhan studies visits to a marked set along walks. Comparing two internal
starting protocols to detect uniform exit rates is local. -/

@[expose] public section

namespace MathlibExt.Probability.EntranceInspectionOddLag
open Matrix Finset

/-- **Unnormalized survival total at an inspection inside a finite block.**
For a symmetric substochastic transition matrix $K$ restricted to the block, sum all
entries of $K^k$. Dividing by the number of block states gives survival for $k$ more
steps when the inspected state is uniform.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, Foundations and Trends in Theoretical Computer Science 7(1–3),
§4.2, Theorem 4.17, p. 93. Vadhan studies walk avoidance over several steps. The comparison of
entrance and inspection samplers is local. -/
noncomputable def total {I : Type*} [Fintype I] [DecidableEq I] (K : Matrix I I ℝ) (k : ℕ) :=
  ∑ i,∑ j,(K^k) i j

/-- **Survival total from the row-deficit starting weights.**
For a symmetric real matrix $K$ on a finite block and every $k$, weighting each site $i$ by its
row deficit $1-\sum_j K_{ij}$ and summing the entries of row $i$ of $K^k$ gives
`total K k - total K (k + 1)`.

Source: derived here. -/
theorem deficit_total {I : Type*} [Fintype I] [DecidableEq I] (K : Matrix I I ℝ)
    (sym : K.IsHermitian) (k : ℕ) :
    (∑ i, (1 - ∑ j, K i j) * ∑ j, (K ^ k) i j) = total K k - total K (k + 1) := by
  have symm (i l : I) : K i l = K l i := by
    have h := congrFun (congrFun sym l) i
    simpa [Matrix.conjTranspose_apply] using h
  have swap (g : I → I → I → ℝ) : ∑ x, ∑ y, ∑ z, g x y z = ∑ z, ∑ y, ∑ x, g x y z := by
    calc ∑ x, ∑ y, ∑ z, g x y z = ∑ x, ∑ z, ∑ y, g x y z :=
          sum_congr rfl fun x _ => sum_comm
      _ = ∑ z, ∑ x, ∑ y, g x y z := sum_comm
      _ = ∑ z, ∑ y, ∑ x, g x y z := sum_congr rfl fun z _ => sum_comm
  simp only [sub_mul, one_mul, sum_sub_distrib, total]
  congr 1
  rw [pow_succ']
  simp only [Matrix.mul_apply, sum_mul, mul_sum]
  rw [swap (fun x y z => K x z * (K ^ k) x y)]
  apply sum_congr rfl; intro z _
  apply sum_congr rfl; intro y _
  apply sum_congr rfl; intro x _
  rw [symm]

/-- **Coincidence of entrance and inspection survival at one odd lag forces equal escape rates.**
Take a nonempty finite block with symmetric nonnegative internal transition weights
and row sums at most one, at least one strictly less than one. At any odd lag $k=2m+3$,
compare a uniform start with the start whose weights are the row deficits
$1-\sum_j K_{ij}$, with total $E$. Survival for $k$ steps is `total K k` divided by the block
size $N$ for the uniform start, and `total K k - total K (k + 1)` divided by $E$ for the
row-deficit start (`deficit_total`). The two agree exactly when all sites have the same
within-block survival probability. The equality is cross-multiplied using $N$ and $E$. No
positivity of the matrix eigenvalues is needed.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, Foundations and Trends in Theoretical Computer Science 7(1–3),
§4.2, Theorem 4.17, p. 93. Vadhan analyzes successive visits of a walk to a set. The single-horizon
comparison of two block sampling protocols is proved here. -/
theorem diagnostic {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I] (K : Matrix I I ℝ)
    (sym : K.IsHermitian) (nn : ∀ i j, 0 ≤ K i j) (rows : ∀ i, (∑ j, K i j) ≤ 1)
    (exits : ∃ i, (∑ j, K i j) < 1) (m : ℕ) :
    let N : ℝ := Fintype.card I; let k := 2*m+3
    let E := N-total K 1
    0<E ∧ (E * total K k = N*(total K k-total K (k+1)) ↔ ∃ c∈Set.Icc (0:ℝ) 1,∀ i,(∑ j,K i j)=c)
        := by
  classical
  intro N k E
  have defE : E=∑ i,(1-∑ j,K i j) := by simp [E,N,total,sum_sub_distrib]
  have posE : 0<E := by
    rw [defE]; obtain ⟨i,hi⟩ := exits
    exact sum_pos' (fun j _ ↦ sub_nonneg.mpr (rows j)) ⟨i,mem_univ _,sub_pos.mpr hi⟩
  have size : 0<N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  let V := sym.eigenvectorUnitary; let z := sym.eigenvalues
  let F := Unitary.conjStarAlgAut ℝ (Matrix I I ℝ) V
  let v := fun j ↦ ∑ i,(V.val) i j
  let w := fun j ↦ (v j)^2
  have spec : K=F (diagonal z) := by simpa [F,V,z,Function.comp_def] using sym.spectral_theorem
  have entry (b : I → ℝ) (i j : I) : F (diagonal b) i j=∑ l,(V.val) i l*b l*(V.val) j l := by
    dsimp only [F]
    rw [Unitary.conjStarAlgAut_apply,Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
    rfl
  have aggregate (b : I → ℝ) (i) : (∑ j,F (diagonal b) i j)=∑ l,(V.val) i l*b l*v l := by
    simp only [entry]; rw [sum_comm]; apply sum_congr rfl; intro l _; rw [←mul_sum]
  have moment (r : ℕ) : total K r=∑ j,w j*z j^r := by
    dsimp only [total]; rw [spec,←map_pow,diagonal_pow]; simp_rw [aggregate]; rw [sum_comm]
    apply sum_congr rfl; intro l _; simp only [←sum_mul,Pi.pow_apply,w,v]; ring
  have mass : ∑ j,w j=N := by have h := moment 0; simpa [total,N,Matrix.one_apply] using h.symm
  let c := total K 1/N
  have center : (∑ j,w j*z j)=N*c := by dsimp only [c]; rw [moment]; simp only [pow_one]; field_simp
  have odd : Odd k := ⟨m+1,by dsimp [k]; omega⟩
  let term := fun j ↦ w j*((z j)^k-c^k)*(z j-c)
  have positive (j) : 0≤term j := by
    dsimp [term]; rcases le_total (z j) c with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        (sub_nonpos.mpr (odd.strictMono_pow.monotone h))) (sub_nonpos.mpr h)
    · exact mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (odd.strictMono_pow.monotone
        h))) (sub_nonneg.mpr h)
  have variance : ∑ j,term j=total K (k+1)-c*total K k := by
    have cell (j) : term j=w j*z j^(k+1)-c*(w j*z j^k)-c^k*(w j*z j)+c^(k+1)*w j := by
      dsimp [term]
      ring
    simp only [cell,sum_sub_distrib,sum_add_distrib,←mul_sum,mass,center,moment]; ring
  refine ⟨posE,?_⟩; constructor
  · intro agree
    have mean : total K 1=N*c := by dsimp [c]; field_simp
    have zero : ∑ j,term j=0 := by
      rw [variance]; apply (mul_eq_zero.mp (show N*(total K (k+1)-c*total K k)=0 by
        dsimp [E] at agree; rw [mean] at agree; linarith only [agree])).resolve_left size.ne'
    have az := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ positive j)).1 zero
    have valid (j) : z j*v j=c*v j := by
      have h := az j (mem_univ _); dsimp [term,w] at h
      rcases mul_eq_zero.mp h with ab|eq
      · rcases mul_eq_zero.mp ab with zz|eq
        · have n : v j=0 := by by_contra bad; exact (pow_ne_zero 2 bad) zz
          simp [n]
        · rw [odd.strictMono_pow.injective (sub_eq_zero.mp eq)]
      · rw [sub_eq_zero.mp eq]
    have eqrow (i : I) : (∑ j,K i j)=c := by
      have row := aggregate z i; rw [←spec] at row
      have one := aggregate (fun _ ↦ 1) i; rw [diagonal_one,map_one] at one
      simp only [Matrix.one_apply,sum_ite_eq,mem_univ,ite_true,mul_one] at one
      rw [row,show c=c*1 by ring,one,mul_sum]; apply sum_congr rfl; intro j _
      linear_combination (V.val i j)*(valid j)
    let i : I := Classical.choice inferInstance
    refine ⟨c,⟨?_,?_⟩,eqrow⟩
    · rw [←eqrow i]; exact sum_nonneg (fun j _ ↦ nn i j)
    · rw [←eqrow i]; exact rows i
  · rintro ⟨a,_,flat⟩
    have next (r) : total K (r+1)=total K r*a := by
      dsimp [total]; rw [pow_succ]; simp only [Matrix.mul_apply, sum_mul]
      apply sum_congr rfl; intro i _; rw [sum_comm]; apply sum_congr rfl; intro j _
      rw [←mul_sum,flat]
    have first := next 0; have z : total K 0=N := by simp [total,N,Matrix.one_apply]
    rw [z] at first; dsimp [E]; rw [first,next k]; ring

end MathlibExt.Probability.EntranceInspectionOddLag
