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

private theorem adjacentRatioFit (m : ℕ) (q k b Q K B : ℝ) (pq : 0 < q) (pQ : 0 < Q)
    (pb : 0 < b) (pB : 0 < B) :
    let R := fun (q k b : ℝ) (i : ℕ) => q*((i:ℝ)+k)*((i:ℝ)+b+1)/(((i:ℝ)+1)*((i:ℝ)+b))
    ((∀ i : Fin 4,R q k b (m+i.val)=R Q K B (m+i.val)) ↔ q=Q ∧ k=K ∧ b=B) ∧
      (∀ i : Fin 3,R (1/2) (11/3) 4 i.val=R (35/72) (22/5) 14 i.val) ∧
        R (1/2) (11/3) 4 3≠R (35/72) (22/5) 14 3 := by
  intro R; refine ⟨⟨?_,?_⟩,by intro i; fin_cases i <;> norm_num [R],by norm_num [R]⟩
  · intro h
    let P := fun t : ℝ => q*(t+k)*(t+b+1)*(t+B)-Q*(t+K)*(t+B+1)*(t+b)
    have z (i : Fin 4) : P ((m:ℝ)+i.val)=0 := by
      have e := h i; dsimp only [R] at e; push_cast at e
      have a : 0≤(m:ℝ)+i.val := by positivity
      have v := (div_eq_div_iff (by positivity) (by positivity)).mp e
      apply mul_right_cancel₀ (show (m:ℝ)+i.val+1≠0 by positivity)
      dsimp only [P]; linear_combination v
    have a := z 0; have b1 := z 1; have c := z 2; have d := z 3
    norm_num [P,Fin.val_zero,Fin.val_one] at a b1 c d
    have same : q=Q := by linear_combination (d-3*c+3*b1-a)/6
    subst Q
    have shape : k=K := by apply mul_left_cancel₀ pq.ne'; linear_combination (c-2*b1+a)/2
    subst K
    have eq : b=B := by
      apply mul_left_cancel₀ pq.ne'; linear_combination a-b1
    exact ⟨rfl,rfl,eq⟩
  · rintro ⟨rfl,rfl,rfl⟩; exact fun _ => rfl

/-- **Four consecutive ratios calibrate a negative-binomial law under affine count sampling.**
Let $q$ be the geometric factor, $k$ the shape, and weight count $j$ by $j+b$ for
$b>0$ before normalizing. The overall reporting efficiency cancels. Ratios of the
next bin to the current one at four consecutive known indices recover all three
parameters. Discarding bins below the first reported index makes no difference.
No knowledge of the normalization constant or of the absolute count masses is used.
Three consecutive ratios at the lower edge can still agree for distinct positive fits.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, considers independent bits with possibly unequal
biases. The shape and linear sampling tilt inverse for a repeated-success count is proved here. -/
theorem affine_count_sampling_inverse (m : ℕ) (q k b Q K B : ℝ) (pq : q ∈ Set.Ioo (0 : ℝ) 1)
    (pQ : Q ∈ Set.Ioo (0 : ℝ) 1) (pk : 0 < k) (pK : 0 < K) (pb : 0 < b) (pB : 0 < B) :
    let mass := fun (q k b : ℝ) (j : ℕ) => ((j:ℝ)+b)*q^j*
      ∏ i∈Finset.range j,(k+i)/((i:ℝ)+1)
    let R := fun q k b j => mass q k b (j+1)/mass q k b j
    ((∀ i : Fin 4,R q k b (m+i.val)=R Q K B (m+i.val)) ↔ q=Q ∧ k=K ∧ b=B) ∧
      (∀ i : Fin 3,R (1/2) (11/3) 4 i.val=R (35/72) (22/5) 14 i.val) ∧
        R (1/2) (11/3) 4 3≠R (35/72) (22/5) 14 3 := by
  intro mass R
  have eq q k b j (pq : 0<q) (pk : 0<k) (pb : 0<b) : R q k b j=
      q*((j:ℝ)+k)*((j:ℝ)+b+1)/(((j:ℝ)+1)*((j:ℝ)+b)) := by
    let p := ∏ i∈Finset.range j,(k+i)/((i:ℝ)+1)
    have pos : 0<p := Finset.prod_pos (fun i _ => by positivity)
    dsimp only [R,mass]; rw [Finset.prod_range_succ,pow_succ,Nat.cast_succ]
    change _*(_*_)*(p*_)/(_*_*p)=_; field_simp [pos.ne']; ring
  have h := adjacentRatioFit m q k b Q K B pq.1 pQ.1 pb pB
  refine ⟨?_,?_,?_⟩
  · simpa only [eq _ _ _ _ pq.1 pk pb,eq _ _ _ _ pQ.1 pK pB] using h.1
  · intro i; rw [eq _ _ _ _ (by norm_num) (by norm_num) (by norm_num),
      eq _ _ _ _ (by norm_num) (by norm_num) (by norm_num)]; exact h.2.1 i
  · rw [eq _ _ _ _ (by norm_num) (by norm_num) (by norm_num),
      eq _ _ _ _ (by norm_num) (by norm_num) (by norm_num)]; exact h.2.2

end MathlibExt.Probability
