/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Basic
public import MathlibExt.Combinatorics.Graph.MaxFlowMinCut
import Mathlib.Tactic

/-!
# Labeled interval-cut slides on an ordered layout

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, cut weight and random cuts, pp. 31–32. Vadhan defines the cut score on a vertex set. The
slide measurements, local recovery identity and orbit ambiguity are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.SlidingIntervalCutContrasts
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Cut score of a symmetric loopless weight table.** Sum the incident weights
of the selected sites and subtract their full internal ordered weight. Each crossing edge
is counted at its selected endpoint; edges with both endpoints selected cancel.
For any real weight table this equals the outgoing cut capacity
`MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.cutCapacity`; see `cut_eq_cutCapacity`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, cut weight and random cuts, pp. 31–32. Vadhan counts crossing edges of a cut. The
real-weight form here supports interval probes and differences of layouts. -/
noncomputable def cut (W : I → I → ℝ) (S : Finset I) :=
  (∑ i ∈ S,∑ j,W i j)-(∑ i ∈ S,∑ j ∈ S,W i j)

/-- Subtracting the internal ordered weight leaves exactly the capacity leaving `S`. -/
theorem cut_eq_cutCapacity (W : I → I → ℝ) (S : Finset I) :
    cut W S = MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.cutCapacity W S := by
  simp only [cut, MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.cutCapacity,
    Finset.sum_sdiff_eq_sub (Finset.subset_univ S), Finset.sum_sub_distrib]

private theorem addSite (W : I → I → ℝ) (sym : ∀ i j, W i j = W j i) (diag : ∀ i, W i i = 0)
    (S : Finset I) (a : I) (absent : a ∉ S) :
    cut W (insert a S)=cut W S+(∑ j,W a j)-2*(∑ i ∈ S,W a i) := by
  dsimp only [cut]; simp_rw [sum_insert absent,sum_add_distrib,diag]
  rw [sum_congr (s₁ := S) rfl (fun i _ ↦ sym i a)]; ring

private theorem rect (W : I → I → ℝ) (sym : ∀ i j, W i j = W j i) (diag : ∀ i, W i i = 0)
    (S : Finset I) (a b : I) (aa : a ∉ S) (bb : b ∉ S) (ne : a ≠ b) :
    cut W (insert a S)+cut W (insert b S)-cut W S-cut W (insert a (insert b S))=2*W a b := by
  have no : a∉insert b S := by simp [ne,aa]
  rw [addSite W sym diag _ a no,addSite W sym diag _ a aa,sum_insert bb]; ring

/-- **Interval slide readings identify the change of every edge under relabeling.**
Use a finite linearly ordered site set and a fixed permutation, for example a one-site
cyclic rotation. Assume symmetric weights with zero diagonal. For every two ordered
endpoints read the slide differences of the open interval, both half-open intervals and
the closed interval. Two tables agree on every such reading iff their edgewise difference
is invariant under the permutation. Knowing one absolute edge value per permutation orbit
of ordered pairs then fixes the remaining ambiguity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, cut weight and random cuts, pp. 31–32. Vadhan analyzes a cut by counting its crossing
edges. The four-interval identity and the full orbit ambiguity for slide measurements are proved
here. -/
theorem fibers [LinearOrder I] (f : Equiv.Perm I) (W V : I → I → ℝ)
    (sw : ∀ i j, W i j = W j i) (sv : ∀ i j, V i j = V j i)
    (dw : ∀ i, W i i = 0) (dv : ∀ i, V i i = 0) :
    let slide := fun (T : I → I → ℝ) S ↦ cut (fun i j ↦ T (f i) (f j)) S-cut T S
    let obs := fun (T : I → I → ℝ) a b ↦
      let S := univ.filter (fun i ↦ a < i ∧ i < b)
      (slide T S,slide T (insert a S),slide T (insert b S),slide T (insert a (insert b S)))
    let invariant := ∀ i j,W (f i) (f j)-V (f i) (f j)=W i j-V i j
    ((∀ i j,i < j → obs W i j=obs V i j) ↔ invariant) ∧
      (invariant → (∀ i j,∃ k : ℕ,W ((f^[k]) i) ((f^[k]) j)=V ((f^[k]) i) ((f^[k]) j)) → W=V) := by
  classical
  intro slide obs invariant
  have mix T (sy : ∀ i j,T i j=T j i) (dg : ∀ i,T i i=0) a b (lt : a < b) :
      let P := obs T a b; P.2.1+P.2.2.1-P.1-P.2.2.2=2*(T (f a) (f b)-T a b) := by
    intro P; let S := univ.filter (fun i ↦ a < i ∧ i < b)
    have h := rect T sy dg S a b (by simp [S]) (by simp [S]) lt.ne
    have k := rect (fun i j ↦ T (f i) (f j)) (fun i j ↦ sy _ _) (fun i ↦ dg _) S a b
      (by simp [S]) (by simp [S]) lt.ne
    dsimp only [P,obs,slide]; change _=_; linear_combination k-h
  constructor
  · constructor
    · intro eq; have low i j (lt : i < j) : W (f i) (f j)-V (f i) (f j)=W i j-V i j := by
        have a := mix W sw dw i j lt; have b := mix V sv dv i j lt
        dsimp only at a b; rw [eq i j lt] at a; linarith only [a,b]
      intro i j; rcases lt_trichotomy i j with lt|lt|lt
      · exact low i j lt
      · subst j; simp [dw,dv]
      · rw [sw (f i),sv (f i),sw i,sv i]; exact low j i lt
    · intro eq; have sub (T U : I → I → ℝ) (S : Finset I) :
          cut T S-cut U S=cut (fun i j ↦ T i j-U i j) S := by
        dsimp [cut]; simp only [sum_sub_distrib]; ring
      have diff S : slide W S=slide V S := by
        have h := congrArg (fun T : I → I → ℝ ↦ cut T S) (funext fun i ↦ funext fun j ↦ eq i j)
        rw [← sub,← sub] at h; dsimp only [slide]; linear_combination h
      intro i j _; dsimp only [obs]; simp only [diff]
  · intro inv hit; funext i j; obtain ⟨k,h⟩ := hit i j
    have it (t : ℕ) : W ((f^[t]) i) ((f^[t]) j)-V ((f^[t]) i) ((f^[t]) j)=W i j-V i j := by
      induction t with
      | zero => rfl
      | succ t ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',inv,ih]
    have z := it k; rw [h,sub_self] at z; exact sub_eq_zero.mp z.symm

end MathlibExt.Combinatorics.SlidingIntervalCutContrasts
