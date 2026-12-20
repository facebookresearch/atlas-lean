/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Certifying reversal across return penalties

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§4.2, Theorem 4.17, p. 93. Vadhan analyzes ordered samples along walks. The two-penalty
certification for a memory-dependent walk is local.
-/

@[expose] public section

namespace MathlibExt.Probability.ReturnPenaltyReversalSweep

/-- **A direction-neutral edge law for a walk with penalized immediate returns.**
The underlying graph has positive symmetric edge weights $w$ and row totals $d$. After
arriving from $i$ at $j$, reduce the weight for immediately returning to $i$ by the
fraction $t$ and normalize by $d_j-tw_{ji}$. Direction neutrality means there are
positive symmetric masses on the ordered pairs such that every three-state trace has
the same mass in reverse. The common scale of all pair masses is immaterial.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§4.2, Theorem 4.17, p. 93. Vadhan studies sequences of graph-walk samples. This memory-dependent
test for reversal is defined here. -/
def neutral {I : Type*} [DecidableEq I] (w : I → I → ℝ) (d : I → ℝ) (t : ℝ) : Prop :=
  ∃ F : I → I → ℝ, (∀ i j, 0<F i j ∧ F i j=F j i) ∧ ∀ i j k,
    F i j * (if i=k then 1-t else 1) * w j k / (d j-t*w j i) =
      F k j * (if i=k then 1-t else 1) * w j i / (d j-t*w j k)

private def rsv {I : Type*} (w : I → I → ℝ) (d : I → ℝ) (t : ℝ) (i j : I) := d i-t*w i j

private theorem respos {I : Type*} {w : I → I → ℝ} {d : I → ℝ} {t : ℝ} (pos : ∀ i j, 0 < w i j)
    (bound : ∀ i j, w i j ≤ d i) (ht : t < 1) (i j : I) : 0 < rsv w d t i j := by
  dsimp [rsv]; nlinarith only [mul_pos (sub_pos.mpr ht) (pos i j),bound i j]

private theorem triangle {I : Type*} [DecidableEq I] (w : I → I → ℝ) (d : I → ℝ) (t : ℝ)
    (pos : ∀ i j, 0 < w i j) (symm : ∀ i j, w i j = w j i) (bound : ∀ i j, w i j ≤ d i)
    (ht : t < 1) (o : I) : neutral w d t ↔ ∀ i j,
      rsv w d t o i*rsv w d t i j*rsv w d t j o = rsv w d t o j*rsv w d t j i*rsv w d t i o := by
  let R := rsv w d t; have rp (i j) : 0 < R i j := respos pos bound ht i j
  constructor
  · rintro ⟨F,ff,tr⟩
    have loc (i j k) : F i j*(w j k*R j k) = F k j*(w j i*R j i) := by
      have h := tr i j k; change _ / R j i = _ / R j k at h
      have fac : (if i=k then 1-t else 1 : ℝ)≠0 := by split_ifs <;> linarith
      have q := (div_eq_div_iff (rp j i).ne' (rp j k).ne').mp h
      apply mul_left_cancel₀ fac; linear_combination q
    intro i j
    have x := loc o i j; have y := loc i j o; have z := loc j o i
    rw [(ff j i).2] at x; rw [(ff o j).2] at y; rw [(ff i o).2] at z
    rw [symm j i] at y; rw [symm o j,symm o i] at z
    have all := congrArg₂ (·*·) (congrArg₂ (·*·) x y) z
    have p : 0 < (F o i * F i j * F j o)*(w i j*w i o*w j o) := by
      exact mul_pos (mul_pos (mul_pos (ff o i).1 (ff i j).1) (ff j o).1)
        (mul_pos (mul_pos (pos i j) (pos i o)) (pos j o))
    apply mul_left_cancel₀ p.ne'; dsimp only [R] at *; linear_combination all
  · intro tri; let scale := fun i ↦ R o i/R i o
    have rel (i j) : scale i*R i j=scale j*R j i := by
      dsimp only [scale]; rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
      exact (div_eq_div_iff (rp i o).ne' (rp j o).ne').2 (tri i j)
    refine ⟨fun i j ↦ scale j*R j i*w j i,fun i j ↦ ⟨?_,?_⟩,?_⟩
    · exact mul_pos (mul_pos (div_pos (rp o j) (rp j o)) (rp j i)) (pos j i)
    · change scale j*R j i*w j i=scale i*R i j*w i j
      rw [rel j i,symm j i]
    · intro i j k; change _ / R j i = _ / R j k
      apply (div_eq_div_iff (rp j i).ne' (rp j k).ne').2; ring

/-- **Reversal at two interior return penalties forces reversal throughout the sweep.**
Give every ordered pair of a nonempty finite state space positive weights, symmetric
between opposite directions, and let $d_i$ be the full outgoing row sum. Consider the
walk on consecutive pairs that suppresses returning to the previous state by $t$.
If possibly different positive symmetric pair laws give reversal invariance of triples
at two distinct penalties strictly between zero and one, such a pair law exists at
every penalty from zero up to but not including one. The base walk can have unequal
row totals; the pair law need not stay fixed while the penalty changes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§4.2, Theorem 4.17, p. 93. Vadhan analyzes ordered samples on graph walks. The finite
certification of all return penalties is established here. -/
theorem sweep {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I] (w : I → I → ℝ)
    (pos : ∀ i j, 0 < w i j) (symm : ∀ i j, w i j = w j i) (s t : ℝ)
    (hs : s ∈ Set.Ioo 0 1) (ht : t ∈ Set.Ioo 0 1) (neq : s ≠ t) :
    let d := fun i ↦ ∑ j,w i j
    neutral w d s → neutral w d t → ∀ u∈Set.Ico (0:ℝ) 1,neutral w d u := by
  classical
  intro d ns nt u hu
  let o : I := Classical.choice inferInstance
  have bd (i j) : w i j ≤ d i := Finset.single_le_sum (fun k _ ↦ (pos i k).le) (Finset.mem_univ j)
  have L := (triangle w d s pos symm bd hs.2 o).1 ns
  have M := (triangle w d t pos symm bd ht.2 o).1 nt
  apply (triangle w d u pos symm bd hu.2 o).2; intro i j
  let a := w o i; let b := w i j; let c := w j o
  let gap := fun x ↦ (d o-x*a)*(d i-x*b)*(d j-x*c)-(d o-x*c)*(d j-x*b)*(d i-x*a)
  have translate (x) : gap x=0 ↔ rsv w d x o i*rsv w d x i j*rsv w d x j o=
      rsv w d x o j*rsv w d x j i*rsv w d x i o := by
    dsimp [gap,a,b,c,rsv]; rw [symm o j,symm j i,symm i o,sub_eq_zero]
  have es := (translate s).2 (L i j); have et := (translate t).2 (M i j)
  apply (translate u).1
  have id : s*t*(s-t)*gap u = u*t*(u-t)*gap s + u*s*(s-u)*gap t := by dsimp [gap]; ring
  rw [es,et] at id
  have z : s*t*(s-t)≠0 := mul_ne_zero (mul_ne_zero hs.1.ne' ht.1.ne') (sub_ne_zero.mpr neq)
  exact (mul_eq_zero.mp (by simpa using id)).resolve_left z

end MathlibExt.Probability.ReturnPenaltyReversalSweep
