/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Partial reversals invisible to stationary pair survival

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transitions, p. 36. Vadhan represents steps by a transition operator. Here the
initial endpoint is unreported and directed stationary traffic is the unknown.
-/

@[expose] public section
namespace MathlibExt.Probability.AnonymousPairSurvivalFlowReversals
open Finset

/-- **Conditional survival from either of the two starting sites.** The four
real coefficients are the entries of the restricted transition table. A zero
horizon permits either start without a move; leaving the table kills the run.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transitions, p. 36. Vadhan represents steps by a matrix. This two-start restricted
path count is defined here. -/
def paths (a b c d : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1,1)
  | n+1 => let v := paths a b c d n; (a*v.1+b*v.2,c*v.1+d*v.2)

/-- **Stationary mass of runs confined to a pair of distinct named sites.**
The initial site is not reported. Masses $u,v$ are strictly positive in the
walk application. Of the four stationary traffic amounts $a,b,c,d$, $a,d$
are loop traffic and $b,c$ run in opposite directions. Divide each row by
its initial mass, allow the indicated number of transitions inside the pair,
and count the total surviving mass. No renormalization follows a transition.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transitions, p. 36. Vadhan takes powers of a transition operator. This confined
observation pools both possible starts with their stationary weights. -/
noncomputable def survive (u v a b c d : ℝ) (k : ℕ) :=
  let z := paths (a/u) (b/u) (c/v) (d/v) k
  u*z.1+v*z.2

private theorem rotate (u v a b c d : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) (k : ℕ) :
    survive u v a b c d k=survive u v a c b d k := by
  have advance (a b c d : ℝ) (n : ℕ) :
      survive u v a b c d (n+2)=(a/u+d/v)*survive u v a b c d (n+1)-
        (a*d-b*c)/(u*v)*survive u v a b c d n := by
    dsimp only [survive,paths]; field_simp; ring
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => dsimp [survive,paths]; field_simp; ring
  | more n ih jh => rw [advance,advance a c b d,jh,ih,mul_comm b c]

/-- **Exactly the balanced partial reversals survive anonymous pair monitoring.**
On finitely many sites the reference traffic is nonnegative with both margins
equal to a fixed positive mass vector. Single-site observations give loop
traffic. A rival with the same margins, loops and one- and two-step pair reads
is precisely a reversal on a symmetric set of edges whose selected net current
at every site is zero. Such a rival then agrees at every longer pair horizon.
Thus consistency of reversals uses current balance, not just unordered edge data.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transitions, p. 36. Vadhan studies finite walk transitions. The anonymous
pair-horizon classification with a prescribed stationary law is proved here. -/
theorem fiber {I : Type*} [Fintype I] (m : I → ℝ) (F G : I → I → ℝ) (pos : ∀ i, 0 < m i)
    (nn : ∀ i j, 0 ≤ F i j) (rows : ∀ i, (∑ j, F i j) = m i) (cols : ∀ i, (∑ j, F j i) = m i) :
    let read := fun (f : I → I → ℝ) i j ↦ survive (m i) (m j) (f i i) (f i j) (f j i) (f j j)
    let legal := (∀ i j,0≤G i j) ∧ (∀ i,(∑ j,G i j)=m i) ∧ (∀ i,(∑ j,G j i)=m i)
    let pair := fun k ↦ ∀ i j,i≠j → read F i j k=read G i j k
    ((legal ∧ (∀ i,G i i=F i i) ∧ pair 1 ∧ pair 2) ↔
      ∃ flip : I → I → Bool,(∀ i j,flip i j=flip j i) ∧
        (∀ i j,G i j=if flip i j then F j i else F i j) ∧
        ∀ i,(∑ j,if flip i j then F i j-F j i else 0)=0) ∧
      ((∀ i,G i i=F i i) → ((∀ k,pair k) ↔ pair 1 ∧ pair 2)) := by
  classical
  intro read legal pair
  have localEq (diag : ∀ i,G i i=F i i) (p : pair 1) (q : pair 2) i j :
      (G i j=F i j ∧ G j i=F j i) ∨ (G i j=F j i ∧ G j i=F i j) := by
    by_cases eq : i=j
    · subst j; exact Or.inl ⟨diag _,diag _⟩
    have h := p i j eq; have h' := q i j eq
    dsimp only [read,survive,paths] at h h'; rw [diag i,diag j] at h h'
    have mi := (pos i).ne'; have mj := (pos j).ne'
    have sum : F i j+F j i=G i j+G j i := by
      field_simp [mi,mj] at h; linear_combination h
    have prod : F i j*F j i=G i j*G j i := by
      field_simp [mi,mj] at h'; apply mul_right_cancel₀ (add_pos (pos i) (pos j)).ne'
      linear_combination h'-(m j*F i i+m i*F j j)*sum
    have z : (G i j-F i j)*(G i j-F j i)=0 := by linear_combination prod-G i j*sum
    rcases mul_eq_zero.mp z with z|z
    · left; constructor <;> linarith only [sum,z]
    · right; constructor <;> linarith only [sum,z]
  have allPairs (eqs : ∀ i j,(G i j=F i j ∧ G j i=F j i) ∨
      (G i j=F j i ∧ G j i=F i j)) (diag : ∀ i,G i i=F i i) k : pair k := by
    intro i j _; dsimp only [read]; rw [diag i,diag j]
    rcases eqs i j with h|h <;> rw [h.1,h.2]
    exact rotate _ _ _ _ _ _ (pos i).ne' (pos j).ne' k
  constructor
  · constructor
    · rintro ⟨ok,diag,p,q⟩; let f := fun i j ↦ decide (G i j≠F i j)
      have edge := localEq diag p q
      have sym i j : f i j=f j i := by
        dsimp [f]
        rcases edge i j with h|h <;> simp [h.1,h.2,ne_comm]
      have val i j : G i j=if f i j then F j i else F i j := by
        dsimp [f]; rcases edge i j with h|h <;> simp [h.1]
      refine ⟨f,sym,val,?_⟩; intro i
      have eq j : (if f i j then F i j-F j i else 0)=F i j-G i j := by rw [val]; split <;> ring
      simp_rw [eq]; rw [sum_sub_distrib,rows,ok.2.1,sub_self]
    · rintro ⟨f,sym,val,bal⟩
      have diag i : G i i=F i i := by simp [val]
      have which i j : (G i j=F i j ∧ G j i=F j i) ∨ (G i j=F j i ∧ G j i=F i j) := by
        rw [val i j,val j i,←sym i j]; split <;> simp_all
      have eq i j : (if f i j then F i j-F j i else 0)=F i j-G i j ∧
          (if f i j then F i j-F j i else 0)=G j i-F j i := by
        rw [val i j,val j i,←sym i j]; split <;> simp_all
      have ok : legal := by
        refine ⟨fun i j ↦ ?_,fun i ↦ ?_,fun i ↦ ?_⟩
        · rw [val]; split <;> apply nn
        · have h := bal i
          simp_rw [fun j ↦ (eq i j).1] at h
          rw [sum_sub_distrib,rows] at h
          linarith
        · have h := bal i
          simp_rw [fun j ↦ (eq i j).2] at h
          rw [sum_sub_distrib,cols] at h
          linarith
      exact ⟨ok,diag,allPairs which diag 1,allPairs which diag 2⟩
  · intro diag; exact ⟨fun h ↦ ⟨h 1,h 2⟩,fun h ↦ allPairs (localEq diag h.1 h.2) diag⟩

end MathlibExt.Probability.AnonymousPairSurvivalFlowReversals
