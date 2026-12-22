/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Recovering a hidden forced success from pair failures

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, pp. 24–25; §3.5.4, second moments, pp. 68–69. Vadhan compares
pairwise and independent readings through second moments. The forced-site model and its
calibration are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.ForcedSuccessSiteCalibration

/-- **Pair failure probability under a hidden forced success.** Background failures
at two distinct sites have independent probabilities $p,q$. Independently select at most
one site to force a success. The two named sites have disjoint selection chances $u,v$.
The failure pair survives only when neither of them is selected.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, pp. 24–25; §3.5.4, second moments, pp. 68–69. Vadhan compares
independent trials through pair statistics. The disjoint forced-site readout is defined here. -/
def pair (u v p q : ℝ) := (1-u-v)*p*q

/-- **Three selectable anchors recover every forced-site chance and baseline failure rate.**
Assume positive background failure probabilities and selection chances between zero
and one, strictly below one. Three distinct sites have positive selection chance. Marginal
and distinct-pair failure probabilities identify every parameter. Their product deficit is
the outer product of the hidden removed failure masses, also after normalization by the
individual marginals. The two-site example has the same readings with different selection
laws even when some site is always selected.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, pp. 24–25; §3.5.4, second moments, pp. 68–69. Vadhan uses pair
moments for independent observations. The forced-success inverse and its two-site ambiguity are
proved here. -/
theorem identify {I : Type*} (p w : I → ℝ) (pp : ∀ i, 0 < p i) (pw : ∀ i, w i ∈ Set.Ico (0 : ℝ) 1)
    (a b c : I) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (pos : 0 < w a ∧ 0 < w b ∧ 0 < w c) :
    let m := fun i ↦ (1-w i)*p i; let z := fun i ↦ w i*p i
    let B := fun i j ↦ pair (w i) (w j) (p i) (p j)
    let D := fun i j ↦ m i*m j-B i j
    (∀ i j,i≠j → 1-B i j/(m i*m j)=(w i/(1-w i))*(w j/(1-w j))) ∧
      (∀ i,∃ j k,i≠j ∧ i≠k ∧ j≠k ∧ D j k≠0 ∧ D i j*D i k/D j k=(z i)^2) ∧
      (∀ v q : I → ℝ,(∀ i,0 ≤ v i*q i) → (∀ i, (1-v i)*q i=m i) →
        (∀ i j,i≠j → pair (v i) (v j) (q i) (q j)=B i j) → w=v ∧ p=q) ∧
      ((1-(1/2:ℝ))*(1/4)=(1-1/4)*(1/6) ∧ (1-(1/2:ℝ))*(1/4)=(1-3/4)*(1/2) ∧
        pair (1/2) (1/2) (1/4) (1/4)=pair (1/4) (3/4) (1/6) (1/2)) := by
  intro m z B D
  have prod i j : D i j=z i*z j := by dsimp [D,B,m,z,pair]; ring
  have others i : ∃ j k,i≠j ∧ i≠k ∧ j≠k ∧ 0 < z j ∧ 0 < z k := by
    have pa := mul_pos pos.1 (pp a); have pb := mul_pos pos.2.1 (pp b)
    have pc := mul_pos pos.2.2 (pp c)
    by_cases h : i=a
    · subst i; exact ⟨b,c,ab,ac,bc,pb,pc⟩
    · by_cases g : i=b
      · subst i; exact ⟨a,c,h,bc,ac,pa,pc⟩
      · exact ⟨a,b,h,g,ab,pa,pb⟩
  have sq i : ∃ j k,i≠j ∧ i≠k ∧ j≠k ∧ D j k≠0 ∧ D i j*D i k/D j k=(z i)^2 := by
    obtain ⟨j,k,ij,ik,jk,x,y⟩ := others i
    refine ⟨j,k,ij,ik,jk,by rw [prod]; exact (mul_pos x y).ne',?_⟩
    rw [prod,prod,prod]; field_simp [x.ne',y.ne']
  refine ⟨?_,sq,?_,by norm_num [pair]⟩
  · intro i j _; dsimp [B,pair,m]; field_simp [(sub_pos.mpr (pw i).2).ne',
      (sub_pos.mpr (pw j).2).ne',(pp i).ne',(pp j).ne']; ring
  · intro v q nn marginal data; let u := fun i ↦ v i*q i
    have alt i j (ne : i≠j) : D i j=u i*u j := by
      dsimp only [D]; rw [← marginal,← marginal j,← data i j ne]; dsimp [pair,u]; ring
    have equal i : z i=u i := by
      obtain ⟨j,k,ij,ik,jk,nz,h⟩ := sq i
      have s := (div_eq_iff nz).mp h; rw [alt i j ij,alt i k ik,alt j k jk] at s
      rw [alt j k jk] at nz
      have eq : (u i)^2=(z i)^2 := by apply mul_right_cancel₀ nz; linear_combination s
      exact ((pow_left_inj₀ (nn i) (mul_nonneg (pw i).1 (pp i).le) (by decide : 2≠0)).mp eq).symm
    have pq : p=q := by
      funext i; have h := marginal i; have e := equal i; dsimp [m,z,u] at h e; linarith
    subst q; exact ⟨funext (fun i ↦ mul_right_cancel₀ (pp i).ne' (equal i)),rfl⟩

end MathlibExt.Probability.ForcedSuccessSiteCalibration
