/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability

/-- **Three factorial overlap moments recover a hidden finite-population design up to duality.**
A uniform fixed-size subset of an $N$-element population meets a fixed marked subset.
Neither subset size is reported; each has at least three elements and misses at least
one population element. Three falling factorial moments of the intersection size give
$N$ and the unordered pair of subset sizes. Two moments can agree at different $N$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, describes a random permutation and its initial
subsets. The inverse for three unknown without-replacement design sizes is proved here. -/
theorem hypergeometric_size_triple (N n k : ℕ) (hn : 3 ≤ n) (hk : 3 ≤ k) (pn : n < N)
    (pk : k < N) :
    let R := fun (N n k : ℕ) (j : ℕ) => ((n:ℝ)-j)*((k:ℝ)-j)/((N:ℝ)-j)
    let M := fun N n k => let t := R N n k; (t 0,t 0*t 1,t 0*t 1*t 2)
    let m := (M N n k).1; let s := (M N n k).2.1; let t := (M N n k).2.2
    let u := s/m; let v := t/s; let D := m-2*u+v
    let size := 2*(1-u+v)/D; let prod := m*size; let sum := prod+1-u*(size-1)
    0<D ∧ size=N ∧ prod=(n:ℝ)*k ∧ sum=n+k ∧
      (∀ j : ℕ,(j:ℝ)^2-sum*j+prod=0 ↔ j=n ∨ j=k) ∧
      (M 10 4 4).1=(M 15 8 3).1 ∧ (M 10 4 4).2.1=(M 15 8 3).2.1 ∧ M 10 4 4≠M 15 8 3 := by
  intro R M m s t0 u v D size prod sum
  have NN : 2<(N:ℝ) := by exact_mod_cast (show 2<N by omega)
  have nn : 2<(n:ℝ) := by exact_mod_cast (show 2<n by omega)
  have kk : 2<(k:ℝ) := by exact_mod_cast (show 2<k by omega)
  have g : 0<R N n k 0 := by
    dsimp only [R]; push_cast; apply div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have gg : 0<R N n k 1 := by
    dsimp only [R]; push_cast; apply div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have U : u=R N n k 1 := by dsimp only [u,m,s,M]; field_simp
  have V : v=R N n k 2 := by dsimp only [v,s,t0,M]; field_simp
  have E j (hj : j≤2) : R N n k j*((N:ℝ)-j)=((n:ℝ)-j)*((k:ℝ)-j) := by
    apply div_mul_cancel₀; have le : (j:ℝ)≤2 := by exact_mod_cast hj
    linarith only [NN,le]
  have z := E 0 (by decide); have o := E 1 (by decide); have t := E 2 (by decide)
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,sub_zero] at z o t
  have id : D*((N:ℝ)*(N-1)*(N-2))=2*((N:ℝ)-n)*((N:ℝ)-k) := by
    dsimp only [D,m,M]; rw [U,V]; linear_combination ((N:ℝ)-1)*(N-2)*z-2*N*(N-2)*o+N*(N-1)*t
  have pD : 0<D := by
    have l : (0:ℝ)<N-n := sub_pos.mpr (by exact_mod_cast pn)
    have r : (0:ℝ)<N-k := sub_pos.mpr (by exact_mod_cast pk)
    apply pos_of_mul_pos_left (id ▸ mul_pos (mul_pos (by norm_num) l) r)
    exact le_of_lt (mul_pos (mul_pos (by linarith only [NN]) (by linarith only [NN]))
      (by linarith only [NN]))
  have sz : size=N := by
    apply (div_eq_iff pD.ne').mpr; dsimp only [D,m,M]; rw [U,V]; linear_combination -z+2*o-t
  have pr : prod=(n:ℝ)*k := by dsimp only [prod,m,M]; rw [sz]; exact z
  have sm : sum=n+k := by dsimp only [sum]; rw [pr,sz,U]; linear_combination -o
  refine ⟨pD,sz,pr,sm,?_,?_⟩
  · intro j; rw [sm,pr,show (j:ℝ)^2-(n+k)*j+n*k=((j:ℝ)-n)*(j-k) by ring,mul_eq_zero]
    simp only [sub_eq_zero,Nat.cast_inj]
  · norm_num [M,R]

end MathlibExt.Probability
