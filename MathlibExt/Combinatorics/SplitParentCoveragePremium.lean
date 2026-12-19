/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic

/-!
# Splitting an activation across residual neighborhood loads

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, distinct neighbors, pp. 81–82; §2.3.1, independent trials, pp. 24–25. Vadhan counts
distinct neighbors of a set. The random split of a shared parent and its coverage-score premium
are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.SplitParentCoveragePremium
open Finset

/-- **Conditional scores before and after independently activating two shards.** The
background has covered weight $b$; $x$ and $y$ are the nonnegative uncovered weights in
two disjoint pieces of the remaining neighborhood. No assumption on how the background
was generated is needed. Both copies use the same activation probability $p$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, distinct neighbors, pp. 81–82; §2.3.1, independent trials, pp. 24–25. Vadhan counts
distinct neighbors. The two activation schemes for residual weighted coverage are defined here.
-/
def scores (p b x y : ℝ) (f : ℝ → ℝ) :=
  ((1-p)*f b+p*f (b+x+y),(1-p)^2*f b+p*(1-p)*(f (b+x)+f (b+y))+p^2*f (b+x+y))

/-- **Splitting a common parent preserves mean coverage but reduces convex scores.**
Allow any finite nonnegative weighting of background configurations. Their two residual
loads are nonnegative, and the common activation probability is strictly between zero and
one. For the square score the decrease is twice the gate variance times the weighted sum
of the load products. It vanishes exactly when every positive-weight background leaves
one shard empty in weight. For every convex score the decrease is nonnegative.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, distinct neighbors, pp. 81–82; §2.3.1, independent trials, pp. 24–25. Vadhan studies
sizes of bipartite neighborhoods. The conditional split premium, risk comparison and equality
case are proved here. -/
theorem premium {I : Type*} [Fintype I] (m b x y : I → ℝ) (p : ℝ) (hp : 0 < p) (hu : p < 1)
    (nn : ∀ i, 0 ≤ m i ∧ 0 ≤ x i ∧ 0 ≤ y i) :
    let gap := fun f ↦ ∑ i,m i*((scores p (b i) (x i) (y i) f).1-(scores p (b i) (x i) (y i) f).2)
    gap id=0 ∧ gap (fun t ↦ t^2)=2*p*(1-p)*∑ i,m i*x i*y i ∧
      (gap (fun t ↦ t^2)=0 ↔ ∀ i,0 < m i → x i=0 ∨ y i=0) ∧
      ∀ f : ℝ → ℝ,ConvexOn ℝ Set.univ f → 0 ≤ gap f := by
  intro gap
  have cell (f : ℝ → ℝ) i : (scores p (b i) (x i) (y i) f).1-(scores p (b i) (x i) (y i) f).2=
      p*(1-p)*(f (b i+x i+y i)+f (b i)-f (b i+x i)-f (b i+y i)) := by dsimp [scores]; ring
  have cross i : 0 ≤ m i*x i*y i := mul_nonneg (mul_nonneg (nn i).1 (nn i).2.1) (nn i).2.2
  have sq : gap (fun t ↦ t^2)=2*p*(1-p)*∑ i,m i*x i*y i := by
    dsimp only [gap]; rw [mul_sum]; apply sum_congr rfl; intro i _; rw [cell]; ring
  refine ⟨?_,sq,?_,?_⟩
  · apply sum_eq_zero; intro i _; rw [cell]; dsimp; ring
  · rw [sq,mul_eq_zero]; have nz : 2*p*(1-p)≠0 := by positivity
    simp only [nz,false_or]; rw [sum_eq_zero_iff_of_nonneg (fun i _ ↦ cross i)]
    constructor
    · intro h i pos; have e := h i (mem_univ i); rcases mul_eq_zero.mp e with e|e
      · exact Or.inl ((mul_eq_zero.mp e).resolve_left pos.ne')
      · exact Or.inr e
    · intro h i _; by_cases z : m i=0; · simp [z]
      rcases h i (lt_of_le_of_ne (nn i).1 (Ne.symm z)) with e|e <;> simp [e]
  · intro f cv; apply sum_nonneg; intro i _; rw [cell]
    apply mul_nonneg (nn i).1; apply mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hu.le))
    let X := x i; let Y := y i; let B := b i
    have px : 0 ≤ X := (nn i).2.1; have py : 0 ≤ Y := (nn i).2.2
    by_cases z : X+Y=0
    · have a : x i=0 := by change X=0; linarith
      have c : y i=0 := by change Y=0; linarith
      rw [a,c]; simp
    · have ps : 0 < X+Y := lt_of_le_of_ne (add_nonneg px py) (Ne.symm z)
      let u := X/(X+Y); let v := Y/(X+Y)
      have uv : u+v=1 := by dsimp [u,v]; field_simp [z]
      have mix (a c : ℝ) (unit : a+c=1) : a*B+c*(B+X+Y)=B+c*(X+Y) := by
        linear_combination B*unit
      have first := cv.2 (Set.mem_univ B) (Set.mem_univ (B+X+Y))
        (div_nonneg py ps.le) (div_nonneg px ps.le) (add_comm u v ▸ uv)
      have second := cv.2 (Set.mem_univ B) (Set.mem_univ (B+X+Y))
        (div_nonneg px ps.le) (div_nonneg py ps.le) uv
      change f (v*B+u*(B+X+Y)) ≤ v*f B+u*f (B+X+Y) at first
      change f (u*B+v*(B+X+Y)) ≤ u*f B+v*f (B+X+Y) at second
      rw [mix _ _ (by linarith only [uv]),div_mul_cancel₀ _ z] at first
      rw [mix _ _ uv,div_mul_cancel₀ _ z] at second
      change 0 ≤ f (B+X+Y)+f B-f (B+X)-f (B+Y)
      have tot : v*f B+u*f (B+X+Y)+(u*f B+v*f (B+X+Y))=f B+f (B+X+Y) := by
        linear_combination (f B+f (B+X+Y))*uv
      linarith only [first,second,tot]

end MathlibExt.Combinatorics.SplitParentCoveragePremium
