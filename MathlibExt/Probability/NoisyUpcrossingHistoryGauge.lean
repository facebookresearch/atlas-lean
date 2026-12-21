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
# Noisy histories of a directed switch

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan describes walk evolution with transition
probabilities. The marked-edge detector and its all-horizon ambiguity are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.NoisyUpcrossingHistoryGauge

/-- **Unnormalized positive-state mass after a gap and a noisy upcrossing report.**
For arbitrary real $p$, $s$, $f$, $g$ this is an algebraic update of a pair of weights. The
previous weighted state has total $t$ and positive mass $z$. A gap of $n$ transitions replaces
the positive mass by $pt+s^n(z-pt)$. A zero-to-one step then carries the weight $f+g$, and every
other step the weight $f$. The result is the new total and positive mass. Read
probabilistically, when the input mass is valid, $p$, $p(1-s)$, $(1-p)(1-s)$, $f$ and $f+g$ lie
in $[0,1]$, and the reports are conditionally independent given the walk: $p$ is the stationary
positive mass, $s$ the persistence eigenvalue, and $f+g$ and $f$ the report probabilities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan describes propagation by transition matrices.
This marked-edge observation operator is defined here. -/
def hit (p s f g : ℝ) (n : ℕ) (v : ℝ × ℝ) : ℝ × ℝ :=
  let z := p*v.1+s^n*(v.2-p*v.1)
  let extra := g*(v.1-z)*(p*(1-s))
  (f*v.1+extra,f*(p*v.1+s*(z-p*v.1))+extra)

/-- **Joint weight of positive reports at specified edge gaps.** Start from the weights
$(1,p)$ and apply `hit` after each indicated number of uninspected transitions; the result is
the total weight. The parameters are arbitrary reals, so this is an algebraic weight. Read
probabilistically, under the conditions stated for `hit`, the start is the stationary law and
the result is the joint probability of positive reports at those edges. Empty gaps between
observations mean consecutive edges.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan models walks with a transition matrix. The joint
noisy upcrossing history is defined here. -/
def history (p s f g : ℝ) (ns : List ℕ) := (ns.foldl (fun v n ↦ hit p s f g n v) (1,p)).1

/-- **Three short histories identify precisely the all-history gauge.** Take stationary
positive masses strictly between zero and one, positive detector gains, and persistence
parameters below one. The single report, consecutive pair, and pair separated by one
silent edge suffice. They determine the detector floor, persistence, and gain times the
stationary upcrossing frequency. No other distinction can be made from joint positive
reports at any finite set of times. Probability semantics requires the transition and
report probabilities to belong to the unit interval.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan gives the transition description of a walk. This
three-reading equivalence and all-gap detector ambiguity are proved here. -/
theorem classify (p s f g P S F G : ℝ) (hp : 0 < p ∧ p < 1) (hP : 0 < P ∧ P < 1)
    (hs : s < 1) (hS : S < 1) (hg : 0 < g) (hG : 0 < G) :
    let h := g*(1-p)*p*(1-s); let H := G*(1-P)*P*(1-S)
    let eq := fun ns ↦ history p s f g ns=history P S F G ns
    (eq [0] ∧ eq [0,0] ∧ eq [0,1] ↔ f=F ∧ s=S ∧ h=H) ∧
      ((∀ ns,eq ns) ↔ f=F ∧ s=S ∧ h=H) := by
  intro h H eq
  have form (p s f g : ℝ) (k : ℕ) :
      let w := g*(1-p)*p*(1-s)
      history p s f g [0]=f+w ∧ history p s f g [0,k]=(f+w)^2-s^k*w^2 := by
    dsimp [history,hit]; constructor <;> ring
  have get (q : eq [0] ∧ eq [0,0] ∧ eq [0,1]) : f=F ∧ s=S ∧ h=H := by
    obtain ⟨a,b,c⟩ := q; dsimp only [eq] at a b c
    rw [(form p s f g 0).1,(form P S F G 0).1] at a
    rw [(form p s f g 0).2,(form P S F G 0).2] at b
    rw [(form p s f g 1).2,(form P S F G 1).2] at c
    change f+h=F+H at a; change (f+h)^2-s^0*h^2=(F+H)^2-S^0*H^2 at b
    change (f+h)^2-s^1*h^2=(F+H)^2-S^1*H^2 at c
    rw [a] at b c
    have pos : 0<h :=
      mul_pos (mul_pos (mul_pos hg (sub_pos.mpr hp.2)) hp.1) (sub_pos.mpr hs)
    have pos' : 0<H := mul_pos (mul_pos (mul_pos hG (sub_pos.mpr hP.2)) hP.1) (sub_pos.mpr hS)
    have wh : h=H := by nlinarith [b,sq_nonneg (h-H)]
    rw [← wh] at c; refine ⟨by linarith,?_,wh⟩
    apply mul_right_cancel₀ (pow_ne_zero 2 pos.ne'); simp only [pow_one] at c; linarith only [c]
  have all (par : f=F ∧ s=S ∧ h=H) : ∀ ns,eq ns := by
    obtain ⟨rfl,rfl,same⟩ := par
    let view := fun (x u z : ℝ) ↦ (u,x*u+(1-x)*z)
    let step := fun (w : ℝ) (n : ℕ) (u z : ℝ) ↦
      (f*u+w*(u-s^n*z),f*s^(n+1)*z+w*(u-s^n*z))
    have norm (x g : ℝ) (n : ℕ) (u z : ℝ) :
        let v := step (g*(1-x)*x*(1-s)) n u z
        hit x s f g n (view x u z)=view x v.1 v.2 := by dsimp [step,hit,view]; congr 1 <;> ring
    have run (ns : List ℕ) (u z : ℝ) :
        (ns.foldl (fun v n ↦ hit p s f g n v) (view p u z)).1=
        (ns.foldl (fun v n ↦ hit P s f G n v) (view P u z)).1 := by
      induction ns generalizing u z with
      | nil => rfl
      | cons n ns ih =>
        simp only [List.foldl_cons]; rw [norm,norm]; change h=G*(1-P)*P*(1-s) at same
        change g*(1-p)*p*(1-s)=G*(1-P)*P*(1-s) at same
        rw [same]; apply ih
    intro ns; simpa [eq,history,view] using run ns 1 0
  exact ⟨⟨get,fun h ↦ ⟨all h _,all h _,all h _⟩⟩,⟨fun h ↦ get ⟨h _,h _,h _⟩,all⟩⟩

end MathlibExt.Probability.NoisyUpcrossingHistoryGauge
