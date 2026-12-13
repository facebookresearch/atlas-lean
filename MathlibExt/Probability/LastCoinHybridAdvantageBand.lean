/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-!
# Full-switch advantage invisible to one-coordinate averaging

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.1, hybrid argument, p. 226. Vadhan replaces one sample at a time in a hybrid argument. Here
averaging one designated coordinate at its reference law must hide the test under every
deterministic pinning of the others.
-/

@[expose] public section
namespace MathlibExt.Probability.LastCoinHybridAdvantageBand
open Finset

/-- **Acceptance table with a single signed interaction.** A subset names the
bits equal to one. The baseline is $a$ and the empty-cell displacement is $k$.
Inserting coordinate $i$ multiplies the displacement by minus its reference
zero-to-one odds. The formula itself is defined even without probability bounds.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.1, hybrid argument, p. 226. Vadhan compares product inputs under successive sample
replacements. Here pinning all but one reference coin leaves the same acceptance mean. -/
noncomputable def score {I : Type*} (r : I → ℝ) (a k : ℝ) (S : Finset I) :=
  a + k * ∏ i ∈ S, -r i

private theorem tube (a t c v : ℝ) (hc : 1 ≤ c) (one : a + t ∈ Set.Icc (0 : ℝ) 1)
    (two : a - c * t ∈ Set.Icc (0 : ℝ) 1) (rad : |v| ≤ |t|) : a + v ∈ Set.Icc (0 : ℝ) 1 := by
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h] at rad; obtain ⟨l,u⟩ := abs_le.mp rad
    constructor <;> nlinarith only [l,u,one.2,two.1,mul_nonneg (sub_nonneg.mpr hc) h]
  · rw [abs_of_nonpos h] at rad; obtain ⟨l,u⟩ := abs_le.mp rad
    have ct := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc) h
    constructor <;> nlinarith only [l,u,one.1,two.2,ct]

/-- **Two assignments determine the full range hidden by one-coordinate averaging.**
On a finite nonempty roster, every reference zero-to-one odds ratio is at least
one. Fix a coordinate of least odds, a baseline in $[0,1]$, and independent
replacement coins with biases in $[0,1]$. A randomized test must stay in the
unit interval and have the baseline mean when any one reference coin is used
with every other bit pinned arbitrarily. Every such table is a single signed
interaction. Its displacement $t$ on the full set minus the least-odds index
ranges over the displayed closed interval. The full-set displacement is the
negative of $t$ times those least odds. Under the simultaneous switch the
attainable means are exactly the given affine image of that interval, even
when the image collapses to one point.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.1, hybrid argument, p. 226. Vadhan compares acceptance across hybrid product laws. The
extremal tables here obey a conditional equality at every pinning, not just equality of average
hybrid scores. -/
theorem attainable {I : Type*} [Fintype I] [DecidableEq I] (o : I) (r p : I → ℝ) (a : ℝ)
    (base : a ∈ Set.Icc (0 : ℝ) 1) (odds : ∀ i, 1 ≤ r i) (least : ∀ i, r o ≤ r i)
    (probs : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    let U := (univ : Finset I); let E := U.erase o; let e := ∏ i∈E,-r i
    let band := Set.Icc (max (-a) ((a-1)/r o)) (min (1-a) (a/r o))
    let legal := fun f : Finset I → ℝ ↦ (∀ S,f S∈Set.Icc (0:ℝ) 1) ∧
      ∀ S i,i∉S → r i*f S+f (insert i S)=(1+r i)*a
    let mass := fun S : Finset I ↦ (∏ i∈S,p i)*(∏ j∈U\S,(1-p j))
    let K := ∏ i,(1-p i-p i*r i)
    (0 ∈ band) ∧ (∀ f,legal f ↔ ∃ t∈band,f=score r a (t/e)) ∧
      (∀ S,0≤mass S) ∧ (∀ y : ℝ,(∃ f,legal f ∧ (∑ S∈U.powerset,mass S*f S)=y) ↔
        ∃ t∈band,y=a+(t/e)*K) := by
  classical
  intro U E e band legal mass K
  let v := fun S : Finset I ↦ ∏ i∈S,-r i; let m := fun S : Finset I ↦ ∏ i∈S,r i
  have pos i : 0<r i := lt_of_lt_of_le zero_lt_one (odds i)
  have mag S : |v S|=m S := by
    dsimp only [v,m]; rw [prod_neg,abs_mul,abs_pow]; simp [abs_of_pos (prod_pos fun i _ ↦ pos i)]
  have mp S : 0<m S := prod_pos fun i _ ↦ pos i
  have ne : e ≠ 0 := by
    have h := mag E
    change |e| = m E at h
    intro z; rw [z, abs_zero] at h; linarith [mp E]
  have top : v U=e*(-r o) := (prod_erase_mul U (fun i ↦ -r i) (mem_univ o)).symm
  have bound S (h : S≠U) : |v S|≤|e| := by
    obtain ⟨i,miss⟩ : ∃ i,i∉S := by by_contra! all; exact h (eq_univ_of_forall all)
    have sub : S⊆U.erase i := fun j hj ↦ mem_erase.mpr ⟨fun eq ↦ miss (eq ▸ hj),mem_univ _⟩
    have le : m S ≤ m (U.erase i) :=
      prod_le_prod_of_subset_of_one_le₀ sub (fun j _ ↦ (pos j).le) (fun j _ _ ↦ odds j)
    have eqi : m (U.erase i)*r i=m U := prod_erase_mul U r (mem_univ _)
    have eqo : m E*r o=m U := prod_erase_mul U r (mem_univ _)
    change |v S|≤|v E|; rw [mag,mag]; apply le.trans; apply (le_of_mul_le_mul_right _ (pos o))
    nlinarith only [eqi,eqo,mul_nonneg (mp (U.erase i)).le (sub_nonneg.mpr (least i))]
  have bounds t : t∈band ↔ a+t∈Set.Icc (0:ℝ) 1 ∧ a-r o*t∈Set.Icc (0:ℝ) 1 := by
    change (max (-a) ((a-1)/r o) ≤ t ∧ t ≤ min (1-a) (a/r o)) ↔ _
    rw [max_le_iff,le_min_iff,div_le_iff₀ (pos o),le_div_iff₀ (pos o)]; constructor
    · rintro ⟨⟨h,j⟩,k,l⟩; constructor <;> constructor <;> linarith only [h,j,k,l]
    · rintro ⟨⟨h,j⟩,k,l⟩; constructor <;> constructor <;> linarith only [h,j,k,l]
  have char (f : Finset I → ℝ) : legal f ↔ ∃ t∈band,f=score r a (t/e) := by
    constructor
    · rintro ⟨unit,pin⟩; let k := f ∅-a
      have table S : f S=a+k*v S := by
        induction S using Finset.induction_on with
        | empty => simp [k,v]
        | @insert i S out ih =>
          have z := pin S i out; rw [ih] at z
          dsimp only [v]; rw [prod_insert out]; dsimp only [v] at z; linear_combination z
      let t := k*e
      have tb : t∈band := by
        apply (bounds t).mpr; constructor
        · exact table E ▸ unit E
        · have z := unit U; rw [table,top] at z; convert z using 1; dsimp only [t]; ring
      exact ⟨t,tb,funext fun S ↦ by simpa [score,t,ne,v] using table S⟩
    · rintro ⟨t,tb,rfl⟩; obtain ⟨l,h⟩ := (bounds t).mp tb; constructor
      · intro S; change a+(t/e)*v S∈_; by_cases z : S=U
        · rw [z,top,←mul_assoc,div_mul_cancel₀ _ ne]; convert h using 1; ring
        · apply tube a t (r o) _ (odds o) l h
          rw [abs_mul,abs_div,div_mul_eq_mul_div,div_le_iff₀ (abs_pos.mpr ne)]
          exact mul_le_mul_of_nonneg_left (bound S z) (abs_nonneg _)
      · intro S i out; dsimp only [score]; rw [prod_insert out]; ring
  have zero : (0:ℝ) ∈ band := (bounds 0).mpr (by simpa using And.intro base base)
  refine ⟨zero,char,fun S ↦ mul_nonneg (prod_nonneg fun i _ ↦ (probs i).1)
      (prod_nonneg fun i _ ↦ sub_nonneg.mpr (probs i).2),?_⟩
  have exp (g : I → ℝ) : (∑ S∈U.powerset,mass S*∏ i∈S,g i)=∏ i,(p i*g i+(1-p i)) := by
    rw [prod_add]; apply sum_congr rfl; intro S _
    dsimp only [mass]; rw [prod_mul_distrib]; ring
  have norm : (∑ S∈U.powerset,mass S)=1 := by simpa using exp (fun _ ↦ 1)
  have calcMean k : (∑ S∈U.powerset,mass S*score r a k S)=a+k*K := by
    have ev : (∑ S∈U.powerset,mass S*v S)=K := by
      have h := exp (fun i ↦ -r i); convert h using 1; apply prod_congr rfl; intro i _; ring
    calc
      _ = ∑ S∈U.powerset,(mass S*a+k*(mass S*v S)) := by
        apply sum_congr rfl; intro S _; change mass S*(a+k*v S)=_; ring
      _ = _ := by rw [sum_add_distrib,←sum_mul,←mul_sum,norm,ev,one_mul]
  intro y; constructor
  · rintro ⟨f,h,e⟩; obtain ⟨t,b,rfl⟩ := (char f).mp h
    exact ⟨t,b,e.symm.trans (calcMean _)⟩
  · rintro ⟨t,b,rfl⟩; exact ⟨_,(char _).mpr ⟨t,b,rfl⟩,calcMean _⟩

end MathlibExt.Probability.LastCoinHybridAdvantageBand
