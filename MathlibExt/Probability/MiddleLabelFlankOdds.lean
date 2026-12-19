/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Source odds from matched and mismatched flanks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, pp. 24–25; §3.5.3, label collisions, pp. 66–67. Vadhan samples
independently and studies equal labels. The two censored flank probes and their inverse are proved
here.
-/

@[expose] public section
namespace MathlibExt.Probability.MiddleLabelFlankOdds
open Finset

/-- **Raw middle-label masses for two opposed flank filters.** Draw three labels
independently from the same law. Keep the middle label only when the left label differs.
The two probes require, respectively, a match or a mismatch on the right. The reporting
efficiency for this middle label is the same in both experiments.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, pp. 24–25; §3.5.3, label collisions, pp. 66–67. Vadhan samples
independent trials and compares addresses for equality. The two flank filters are defined here.
-/
def flank (p e : ℝ) := (e*p^2*(1-p),e*p*(1-p)^2)

/-- **Separately normalized flank reports identify the entire positive source.**
Suppose each label probability is strictly between zero and one, the probabilities sum to
one on a finite alphabet, and all label efficiencies and both retained fractions are
positive. The ratio of the observed histograms determines odds up to one common factor.
There is exactly one positive factor yielding probabilities of total mass one. It recovers
every probability and all relative efficiencies, regardless of the two unreported totals.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, pp. 24–25; §3.5.3, label collisions, pp. 66–67. Vadhan compares
independent samples through equality events. The source-odds inverse under two censored flank
patterns is proved here. -/
theorem recover {I : Type*} [Fintype I] (o : I) (p e U V : I → ℝ) (A B : ℝ)
    (pu : 0 < A) (pv : 0 < B) (hp : ∀ i, 0 < p i ∧ p i < 1) (he : ∀ i, 0 < e i)
    (norm : (∑ i, p i) = 1) (obs : ∀ i, U i = (flank (p i) (e i)).1 / A ∧
      V i = (flank (p i) (e i)).2 / B) :
    let R := fun i ↦ U i/V i; let P := fun k i ↦ k*R i/(1+k*R i)
    let E := fun i ↦ U i/((p i)^2*(1-p i))
    (∀ i,P (A/B) i=p i) ∧ (∀ k : ℝ,0 < k → ((∑ i,P k i)=1 ↔ k=A/B)) ∧
      (∀ i,E i/E o=e i/e o) ∧
      ∀ q f : I → ℝ,∀ a b : ℝ,0 < a → 0 < b → (∀ i,0 < q i ∧ q i < 1) →
        (∀ i,0 < f i) → (∑ i,q i)=1 →
        (∀ i,U i=(flank (q i) (f i)).1/a ∧ V i=(flank (q i) (f i)).2/b) →
          q=p ∧ ∀ i,f i/f o=e i/e o := by
  classical
  intro R P E
  have invert (q f : I → ℝ) (a b : ℝ) (pa : 0 < a) (pb : 0 < b)
      (pos : ∀ i,0 < q i ∧ q i < 1) (pf : ∀ i,0 < f i)
      (data : ∀ i,U i=(flank (q i) (f i)).1/a ∧ V i=(flank (q i) (f i)).2/b) i :
      0 < R i ∧ P (a/b) i=q i ∧ U i/((q i)^2*(1-q i))=f i/a := by
    obtain ⟨low,hi⟩ := pos i; have rem := sub_pos.mpr hi
    have rr : R i=(b/a)*(q i/(1-q i)) := by
      dsimp only [R]; rw [(data i).1,(data i).2]; dsimp only [flank]
      field_simp [pa.ne',pb.ne',low.ne',rem.ne',(pf i).ne']
    have rp : 0 < R i := rr ▸ mul_pos (div_pos pb pa) (div_pos low rem)
    refine ⟨rp,?_,?_⟩
    · dsimp only [P]; apply (div_eq_iff (add_pos zero_lt_one (mul_pos (div_pos pa pb) rp)).ne').mpr
      rw [rr]; field_simp [pa.ne',pb.ne',rem.ne']; ring
    · rw [(data i).1]; dsimp only [flank]; field_simp [pa.ne',low.ne',rem.ne']
  have model := invert p e A B pu pv hp he obs
  have sum : (∑ i,P (A/B) i)=1 := by simp_rw [fun i ↦ (model i).2.1]; exact norm
  have strict k l (pk : 0 < k) (kl : k<l) : (∑ i,P k i)<∑ i,P l i := by
    have one i : P k i<P l i := by
      have h := (model i).1; dsimp only [P]
      apply (div_lt_div_iff₀ (add_pos zero_lt_one (mul_pos pk h))
        (add_pos zero_lt_one (mul_pos (pk.trans kl) h))).mpr
      nlinarith only [mul_pos (sub_pos.mpr kl) h]
    exact sum_lt_sum (fun i _ ↦ (one i).le) ⟨o,mem_univ o,one o⟩
  have scale k (pk : 0 < k) : (∑ i,P k i)=1 ↔ k=A/B := by
    constructor
    · intro eq; rcases lt_trichotomy k (A/B) with h|h|h
      · have t := strict k _ pk h; linarith only [eq,sum,t]
      · exact h
      · have t := strict _ k (div_pos pu pv) h; linarith only [eq,sum,t]
    · rintro rfl; exact sum
  have eff i : E i/E o=e i/e o := by
    dsimp only [E]; rw [(model i).2.2,(model o).2.2]; field_simp [pu.ne',(he o).ne']
  refine ⟨fun i ↦ (model i).2.1,scale,eff,?_⟩
  intro q f a b pa pb pq pf nq data; have alt := invert q f a b pa pb pq pf data
  have k := (scale (a/b) (div_pos pa pb)).mp (by simp_rw [fun i ↦ (alt i).2.1]; exact nq)
  have qp : q=p := by funext i; rw [← (alt i).2.1,k,(model i).2.1]
  subst q; refine ⟨rfl,?_⟩; intro i; rw [← eff]; dsimp only [E]; rw [(alt i).2.2,(alt o).2.2]
  field_simp [pa.ne',(pf o).ne']

end MathlibExt.Probability.MiddleLabelFlankOdds
