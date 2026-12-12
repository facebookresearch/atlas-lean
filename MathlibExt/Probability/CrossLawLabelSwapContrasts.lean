/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic

/-!
# Label-swap collision contrasts for two sources

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, equality of hash addresses, pp. 66–67; §6.2.1, collisions, pp. 179–180. Vadhan uses
equality events to study collisions. The relabeling intervention and coupled reconstruction of two
profiles are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.CrossLawLabelSwapContrasts
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Decrease in cross-source collisions after swapping two names on the right.**
For two independent categorical draws with masses $p,q$, the baseline probability of
agreement is their scalar product. Apply the transposition to the second draw only.
The signed decrease is also defined for arbitrary real profiles, including centered ones.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, equality of hash addresses, pp. 66–67; §6.2.1, collisions, pp. 179–180. Vadhan uses
equality probabilities when analyzing hash collisions. The unilateral swap statistic is defined
here. -/
noncomputable def loss (p q : I → ℝ) (i j : I) :=
  (∑ k,p k*q k)-(∑ k,p k*q (Equiv.swap i j k))

private theorem formula (p q : I → ℝ) (i j : I) : loss p q i j=(p i-p j)*(q i-q j) := by
  classical
  by_cases eq : i=j; · subst j; simp [loss]
  dsimp [loss]; rw [← sum_sub_distrib,← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm eq,mem_univ j⟩)]
  have zero k (hk : k∈(univ.erase i).erase j) : p k*q k-p k*q (Equiv.swap i j k)=0 := by
    obtain ⟨kj,hi⟩ := mem_erase.mp hk
    rw [Equiv.swap_apply_of_ne_of_ne (mem_erase.mp hi).1 kj,sub_self]
  rw [sum_eq_zero zero]; simp [Equiv.swap_apply_left,Equiv.swap_apply_right]; ring

/-- **Two common normalized anchors synchronize all coordinatewise root choices.**
Translate the profiles separately and scale each by its nonzero difference on a common
anchor pair. In these coordinates both profiles are zero at one anchor and one at the
other; normalize each measured contrast by the original anchor contrast. Over a finite
label set two normalized pairs then have identical losses precisely when they agree as
functions up to a single exchange. In original units separate translations and reciprocal
nonzero rescalings cannot change any swap loss.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, equality of hash addresses, pp. 66–67; §6.2.1, collisions, pp. 179–180. Vadhan evaluates
collisions of independent draws. The label contrasts, two-anchor normalization and global
ambiguity criterion are proved here. -/
theorem identify (p q u v : I → ℝ) (a b : I) (a0 : p a = 0 ∧ q a = 0 ∧ u a = 0 ∧ v a = 0)
    (b1 : p b = 1 ∧ q b = 1 ∧ u b = 1 ∧ v b = 1) :
    (loss p q=loss u v ↔ (p=u ∧ q=v) ∨ (p=v ∧ q=u)) ∧
      ∀ k c d : ℝ,k≠0 → loss (fun i ↦ c+k*p i) (fun i ↦ d+q i/k)=loss p q := by
  obtain ⟨pa,qa,ua,va⟩ := a0; obtain ⟨pb,qb,ub,vb⟩ := b1
  constructor
  · constructor
    · intro eq; have diff i j := congrFun (congrFun eq i) j; simp only [formula] at diff
      have prod i : p i*q i=u i*v i := by simpa [pa,qa,ua,va] using diff i a
      have sum i : p i+q i=u i+v i := by
        have h := diff i b; rw [pb,qb,ub,vb] at h; linear_combination prod i-h
      have choices i : (p i=u i ∧ q i=v i) ∨ (p i=v i ∧ q i=u i) := by
        have root : (p i-u i)*(p i-v i)=0 := by linear_combination p i*sum i-prod i
        rcases mul_eq_zero.mp root with h|h <;> rw [sub_eq_zero] at h
        · exact Or.inl ⟨h,by linarith only [h,sum i]⟩
        · exact Or.inr ⟨h,by linarith only [h,sum i]⟩
      have sync (i j : I) (x : p i=u i ∧ q i=v i) (y : p j=v j ∧ q j=u j) :
          p i=q i ∨ p j=q j := by
        have h := diff i j; rw [← x.1,← x.2,← y.1,← y.2] at h
        have z : (p i-q i)*(p j-q j)=0 := by linear_combination h
        simpa [mul_eq_zero,sub_eq_zero] using z
      by_cases all : ∀ i,p i=u i ∧ q i=v i
      · exact Or.inl ⟨funext fun i ↦ (all i).1,funext fun i ↦ (all i).2⟩
      · push Not at all; obtain ⟨j,no⟩ := all
        have back := (choices j).resolve_left (by tauto)
        have ne : p j≠q j := by rintro e; have := back.1; have := back.2; grind
        have every i : p i=v i ∧ q i=u i := by
          rcases choices i with x|y; · have z := (sync i j x back).resolve_right ne; grind
          exact y
        exact Or.inr ⟨funext fun i ↦ (every i).1,funext fun i ↦ (every i).2⟩
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩); · rfl
      funext i j; rw [formula,formula,mul_comm]
  · intro k c d nz; funext i j; rw [formula,formula]; field_simp [nz]; ring

end MathlibExt.Probability.CrossLawLabelSwapContrasts
