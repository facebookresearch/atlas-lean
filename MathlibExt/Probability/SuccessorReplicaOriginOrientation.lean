/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic

/-!
# Origin ambiguity in successor-read cycles

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan discusses independent repetitions. The common
unreported origin, its private forwarding probability and the unknown successor permutation are
introduced here.
-/

@[expose] public section
namespace MathlibExt.Probability.SuccessorReplicaOriginOrientation

/-- **Mass of a repeated label followed by a different singleton.** A latent
origin $i$ of mass $w_i$ sends each of three conditionally independent replies
to its successor with probability $r_i$, and otherwise reports itself. For
distinct $i,j$ count the ordered sequence $(i,i,j)$, not all three orders.
Only an arc joining those labels can produce it, in either orientation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan repeats randomized trials. The common latent
origin and its two possible replies are defined here. -/
noncomputable def mixed {I : Type*} [DecidableEq I] (f : I ≃ I) (w r : I → ℝ) (i j : I) :=
  (if f i=j then w i*(1-r i)^2*r i else 0)+(if f j=i then w j*(r j)^2*(1-r j) else 0)

private theorem ratios (w r W R : ℝ) (pw : 0 < w) (pr : r ∈ Set.Ioo (0 : ℝ) 1)
    (h : w * (1 - r) ^ 2 * r = W * (1 - R) ^ 2 * R)
    (k : w * r ^ 2 * (1 - r) = W * R ^ 2 * (1 - R)) : w = W ∧ r = R := by
  have pos := sub_pos.mpr pr.2
  have eq : (r-R)*(w*r*(1-r))=0 := by linear_combination (1-R)*k-R*h
  have same := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right
    (mul_pos (mul_pos pw pr.1) pos).ne')
  subst R
  refine ⟨?_,rfl⟩
  apply mul_right_cancel₀ (mul_pos (sq_pos_of_pos pos) pr.1).ne'
  linear_combination h

/-- **Only whole successor orbits may exchange the origins of mixed triples.**
Both successor rules are bijections with neither fixed points nor two-cycles.
All origin masses are positive and all forwarding probabilities are strictly
between zero and one in both fits. For equal off-diagonal registers, each arc
either keeps its origin, mass and rate, or reverses, transporting its mass to
the other end and complementing its rate. These conditions suffice. Moreover
the decision to keep an arc agrees with the decision on its successor, so one
cannot independently swap the origin of a single edge on a longer cycle.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan considers independent repetitions. The
classification of compatible origin assignments for successor-supported replicates is proved
here. -/
theorem orient {I : Type*} [DecidableEq I] (f F : I ≃ I) (w r W R : I → ℝ)
    (nf : ∀ i, f (f i) ≠ i) (nF : ∀ i, F (F i) ≠ i)
    (pos : ∀ i, 0 < w i ∧ r i ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < W i ∧ R i ∈ Set.Ioo (0 : ℝ) 1) :
    let obs := ∀ i j,i≠j → mixed f w r i j=mixed F W R i j
    let edges := ∀ i,(F i=f i ∧ w i=W i ∧ r i=R i) ∨
      (F (f i)=i ∧ w i=W (f i) ∧ r i=1-R (f i))
    (obs ↔ edges) ∧ (obs → ∀ i,(F i=f i ↔ F (f i)=f (f i))) := by
  intro obs edges
  have live i : i≠f i := by intro h; exact nf i ((congrArg f h).symm.trans h.symm)
  have short i (e : F i=f i) : F (f i)≠i := by simpa only [←e] using nF i
  have edgeFit (ok : obs) : edges := by
    intro i; let j := f i
    have a := ok i j (live i); have b := ok j i (live i).symm
    have neq : f j≠i := nf i
    simp only [mixed,show f i=j by rfl,ite_true,ite_eq_right neq,add_zero,zero_add] at a b
    by_cases h : F i=j
    · left
      have k : F j≠i := short i h
      simp only [ite_eq_left h,ite_eq_right k,zero_add,add_zero] at a b
      exact ⟨h,ratios _ _ _ _ (pos i).1 (pos i).2.1 a b⟩
    · simp only [ite_eq_right h,zero_add,add_zero] at a b; by_cases k : F j=i
      · rw [ite_eq_left k] at a b
        right
        refine ⟨k,ratios _ _ _ (1-R j) (pos i).1 (pos i).2.1 ?_ ?_⟩
        · linear_combination a
        · linear_combination b
      · rw [ite_eq_right k] at a
        have z := mul_pos (mul_pos (pos i).1
              (sq_pos_of_pos (sub_pos.mpr (pos i).2.1.2))) (pos i).2.1.1
        linarith only [a,z]
  have agree (e : edges) i : F i=f i ↔ F (f i)=f (f i) := by
    constructor
    · intro h; rcases e (f i) with a|a
      · exact a.1
      · have z := F.injective (a.1.trans h.symm); exact False.elim (nf i z)
    · intro h; rcases e i with a|a
      · exact a.1
      · exact False.elim (nf i (h.symm.trans a.1))
  have back (e : edges) i : F i=f i ∨ f (F i)=i := by
    by_cases h : F i=f i
    · exact Or.inl h
    · right; let k := f.symm i; have fk : f k=i := f.apply_symm_apply i
      rcases e k with a|a
      · have eq := (agree e k).mp a.1; rw [fk] at eq; contradiction
      · have eq := a.1; rw [fk] at eq; rw [eq,fk]
  refine ⟨⟨edgeFit,?_⟩,fun ok ↦ agree (edgeFit ok)⟩; intro e
  have both i : mixed f w r i (f i)=mixed F W R i (f i) ∧
      mixed f w r (f i) i=mixed F W R (f i) i := by
    rcases e i with a|a
    · simp [mixed,nf i,a.1,a.2.1,a.2.2,short i a.1]
    · have k : F i≠f i := by intro h; exact short i h a.1
      simp [mixed,nf i,a.1,k,a.2.1,a.2.2]
  intro i j ij; by_cases a : f i=j
  · subst j; exact (both i).1
  · by_cases b : f j=i
    · subst i; exact (both j).2
    · have missing i j (l : f i≠j) (h : f j≠i) : F i≠j := by
        intro z; rcases back e i with k|k <;> grind
      simp [mixed,a,b,missing i j a b,missing j i b a]

end MathlibExt.Probability.SuccessorReplicaOriginOrientation
