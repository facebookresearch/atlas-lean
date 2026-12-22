/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Discrete competing clocks with unreported ties

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent binary trials, pp. 22–23; §2.3.1, sampling, p. 24. Vadhan uses independent
repetitions and samples. The censored tie model and its identified hazard intervals are proved
here.
-/

@[expose] public section
namespace MathlibExt.Probability.PriorityTiedRaceHazardInverse
open Set

/-- **Credited hazards in a discrete race.** Conditional on entering the time bin,
two clocks ring independently with probabilities $x,y$. A simultaneous ring is credited to
the first clock with probability $w$, and otherwise to the second.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent binary trials, pp. 22–23; §2.3.1, sampling, p. 24. Vadhan uses independent
binary trials. The tie-censored two-clock observation is defined here. -/
def credit (w x y : ℝ) := (x-(1-w)*x*y,y-w*x*y)

/-- **Sharp inversion of a race bin with unreported ties.** Suppose the two credited
hazards are nonnegative and sum to less than one. For each tie priority in the closed unit
interval, exactly one pair of clock hazards in the unit interval produces these observations.
Without knowing the priority, the first hazard ranges from its credited mass $a$ to
$a/(1-b)$, endpoints included. The second then equals $(a+b-x)/(1-x)$. Neither constant
hazards nor strict positivity of the two observed causes is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent binary trials, pp. 22–23; §2.3.1, sampling, p. 24. Vadhan discusses
independent trials. The priority-dependent inverse and the full partially identified interval are
proved here. -/
theorem inverse (a b : ℝ) (an : 0 ≤ a) (bn : 0 ≤ b) (surv : a + b < 1) :
    let U := Icc (0:ℝ) 1; let s := a+b; let y := fun x : ℝ ↦ (s-x)/(1-x)
    let fits := fun w (z : ℝ × ℝ) ↦ z.1∈U ∧ z.2∈U ∧ credit w z.1 z.2=(a,b)
    (∀ w ∈ U,∃! z,fits w z) ∧ (∀ x, (∃ w ∈ U,∃ v,fits w (x,v)) ↔ x∈Icc a (a/(1-b))) ∧
      ∀ w x v,fits w (x,v) → v=y x := by
  intro U s y fits; let D := Icc (0:ℝ) s
  have sn : 0≤s := add_nonneg an bn; have live : 0 < 1-s := sub_pos.mpr surv
  have den {x : ℝ} (h : x∈D) : 0 < 1-x := sub_pos.mpr (h.2.trans_lt surv)
  have bu : 0 < 1-b := by linarith
  let lower := fun x : ℝ ↦ (1-s)*x/(1-x)
  let f := fun w x : ℝ ↦ w*x+(1-w)*lower x
  have ly {x : ℝ} (h : x∈D) : y x∈U :=
    ⟨div_nonneg (sub_nonneg.mpr h.2) (den h).le,(div_le_one (den h)).mpr (by linarith only [live])⟩
  have vals w x (h : x∈D) : credit w x (y x)=(f w x,s-f w x) := by
    dsimp [credit,y,f,lower]; congr 1 <;> field_simp [(den h).ne'] <;> ring
  have locate w x v (g : fits w (x,v)) : x∈D ∧ v=y x := by
    obtain ⟨hx,hv,eq⟩ := g; have l := congrArg Prod.fst eq; have r := congrArg Prod.snd eq
    change x-(1-w)*x*v=a at l; change v-w*x*v=b at r
    have e : x+(1-x)*v=s := by dsimp [s]; linarith only [l,r]
    have xd : x∈D := ⟨hx.1,by linarith only [e,mul_nonneg (sub_nonneg.mpr hx.2) hv.1]⟩
    refine ⟨xd,(eq_div_iff (den xd).ne').mpr (by linarith only [e])⟩
  have realizes w x (xd : x∈D) (root : f w x=a) : fits w (x,y x) := by
    refine ⟨⟨xd.1,xd.2.trans surv.le⟩,ly xd,?_⟩; rw [vals w x xd,root]; dsimp [s]; congr 1; ring
  have inc {x z : ℝ} (hx : x∈D) (hz : z∈D) (lt : x < z) : lower x < lower z := by
    apply (div_lt_div_iff₀ (den hx) (den hz)).mpr
    nlinarith only [mul_pos live (sub_pos.mpr lt)]
  have top x (h : x∈D) : lower x≤x := by
    apply (div_le_iff₀ (den h)).mpr; nlinarith only [mul_nonneg h.1 (sub_nonneg.mpr h.2)]
  have ff w (x : ℝ) (v : ℝ) (g : fits w (x,v)) : f w x=a := by
    obtain ⟨xd,eq⟩ := locate _ _ _ g; have h := g.2.2
    change credit w x v=(a,b) at h; rw [eq,vals w x xd] at h
    exact congrArg Prod.fst h
  refine ⟨?_,?_,fun w x v h ↦ (locate w x v h).2⟩
  · intro w hw; have cont : ContinuousOn (f w) D := by
      dsimp [f,lower]; fun_prop (disch := intro x hx; exact (den hx).ne')
    have root : a∈Icc (f w 0) (f w s) := by
      have es : f w s=s := by dsimp [f,lower]; field_simp [live.ne']; ring
      rw [es]; exact ⟨by simpa [f,lower] using an,by dsimp [s]; linarith⟩
    obtain ⟨x,hx,hit⟩ := intermediate_value_Icc sn cont root
    refine ⟨(x,y x),realizes _ _ hx hit,?_⟩; rintro ⟨z,v⟩ ok
    obtain ⟨hz,eq⟩ := locate w z v ok
    have strict : StrictMonoOn (f w) D := by
      intro i hi j hj lt; dsimp [f]; have l := inc hi hj lt
      by_cases ew : w=1; · simp [ew,lt]
      nlinarith only [mul_pos (sub_pos.mpr (lt_of_le_of_ne hw.2 ew)) (sub_pos.mpr l),
        mul_nonneg hw.1 (sub_nonneg.mpr lt.le)]
    have same := strict.injOn hz hx ((ff _ _ _ ok).trans hit.symm)
    exact Prod.ext same (eq.trans (congrArg y same))
  · intro x; constructor
    · rintro ⟨w,hw,v,ok⟩; have h := (locate w x v ok).1; have hit := ff _ _ _ ok
      have le := top x h; refine ⟨?_,(le_div_iff₀ bu).mpr ?_⟩
      · dsimp [f] at hit; nlinarith only [hit,mul_nonneg (sub_nonneg.mpr hw.2) (sub_nonneg.mpr le)]
      · have L : lower x≤a := by
          dsimp [f] at hit; nlinarith only [hit,mul_nonneg hw.1 (sub_nonneg.mpr le)]
        have v := (div_le_iff₀ (den h)).mp L; dsimp [s] at v; linarith only [v]
    · rintro ⟨lo,hi⟩; have xd : x∈D := by
        refine ⟨an.trans lo,?_⟩
        have u : a/(1-b)≤s := (div_le_iff₀ bu).mpr (by
          dsimp [s]; nlinarith only [mul_nonneg bn live.le])
        exact hi.trans u
      have low : lower x≤a := (div_le_iff₀ (den xd)).mpr (by
        have h := (le_div_iff₀ bu).mp hi; dsimp [s]; linarith)
      obtain ⟨w,box,hit⟩ := intermediate_value_Icc (show (0:ℝ)≤1 by norm_num) (f := fun w ↦ f w x)
        (by dsimp [f]; fun_prop) (show a∈Icc (f 0 x) (f 1 x) by simpa [f] using And.intro low lo)
      exact ⟨w,box,y x,realizes _ _ xd hit⟩

end MathlibExt.Probability.PriorityTiedRaceHazardInverse
