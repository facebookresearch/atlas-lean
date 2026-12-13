/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic

/-!
# Speed ties between individual closed trajectories

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.17, p. 93. Vadhan studies ordered observations along graph walks. The likelihood
tie bound for a two-state speed sweep is local.
-/

@[expose] public section

namespace MathlibExt.Probability.ClosedTraceSpeedTies

/-- **Length-normalized likelihood numerator of a closed binary trace.**
Use transition probabilities $1/(1+z)$ from zero and $r/(1+z)$ from one, where
$0<r<1$ and $z>0$. A trace starting and ending at zero has $k$ complete excursions,
$a$ zero stays, and $b$ one stays. Omitting the common denominator $(1+z)^{2k+a+b}$
leaves the displayed weight for this particular trace, not for its entire count class.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.17, p. 93. Vadhan uses products of transition weights for ordered walk
observations. This fixed-bias speed family is defined here. -/
noncomputable def weight (r : ℝ) (k a b : ℕ) (z : ℝ) := r^k*z^a*(z+1-r)^b

/-- **Closed-trace likelihoods have at most two isolated speed ties, and two occur.**
Fix $0<r<1$. Compare two closed trace inventories of the same total transition count.
If their likelihoods agree at three different positive speed parameters in increasing
order, both excursion counts and both stay counts coincide. The limit of two ties is
attainable: for $r=3/4$ the individual five-step paths 001010 and 011110 tie once on
each side of $z=1/4$, with their likelihood order reversed at the middle probe. The
initial zero is included in both displayed paths; this is not a statement about pooled
probabilities of all paths having a given inventory.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.17, p. 93. Vadhan analyzes observations along a walk. The sharp number of
isolated speed ties at fixed stationary odds is local. -/
theorem threshold (r : ℝ) (rate : r ∈ Set.Ioo 0 1) (k a b h c d : ℕ)
    (lengths : 2 * k + a + b = 2 * h + c + d) :
    (∀ x y z : ℝ, 0<x → x<y → y<z → weight r k a b x=weight r h c d x →
      weight r k a b y=weight r h c d y → weight r k a b z=weight r h c d z →
      k=h ∧ a=c ∧ b=d) ∧
    (let Δ := fun t ↦ weight (3/4) 2 1 0 t - weight (3/4) 1 0 3 t
     Δ (1/100)<0 ∧ 0<Δ (1/4) ∧ Δ 1<0 ∧
       ∃ u∈Set.Ioo (1/100:ℝ) (1/4), ∃ v∈Set.Ioo (1/4:ℝ) 1, Δ u=0 ∧ Δ v=0) := by
  constructor
  · intro x y z px xy yz ex ey ez
    let A : ℝ := (a:ℝ)-c; let B : ℝ := (b:ℝ)-d
    let F := fun t : ℝ ↦ ((k:ℝ)-h)*Real.log r+A*Real.log t+B*Real.log (t+1-r)
    have logw (k a b) (t : ℝ) (pt : 0<t) : Real.log (weight r k a b t) =
        k*Real.log r + a*Real.log t + b*Real.log (t+1-r) := by
      have s : 0<t+1-r := by linarith only [pt,rate.2]
      simp only [weight,Real.log_mul (mul_pos (pow_pos rate.1 _) (pow_pos pt _)).ne' (pow_pos s
          _).ne',
        Real.log_mul (pow_pos rate.1 _).ne' (pow_pos pt _).ne',Real.log_pow]
    have vanish t (pt : 0<t) (e : weight r k a b t=weight r h c d t) : F t=0 := by
      have eq := congrArg Real.log e; rw [logw _ _ _ _ pt,logw _ _ _ _ pt] at eq
      dsimp [F,A,B]; linarith only [eq]
    have slope (t : ℝ) (pt : 0<t) : HasDerivAt F (A*t⁻¹+B/(t+1-r)) t := by
      have st : t+1-r≠0 := by linarith only [pt,rate.2]
      have u := ((hasDerivAt_id t).add_const 1).sub_const r
      have eq := ((Real.hasDerivAt_log pt.ne').const_mul A).const_add (((k:ℝ)-h)*Real.log r)
      convert eq.add ((u.log st).const_mul B) using 1
      · rfl
      · simp only [id_eq,div_eq_mul_inv,one_mul]
    have crit (v w : ℝ) (vp : 0<v) (less : v<w) (fv : F v=0) (fw : F w=0) :
        ∃ t∈Set.Ioo v w, (A+B)*t+A*(1-r)=0 := by
      obtain ⟨t,ht,der⟩ := exists_deriv_eq_zero less (fun t m ↦
        (slope t (vp.trans_le m.1)).continuousAt.continuousWithinAt) (fv.trans fw.symm)
      have pt := vp.trans ht.1; have s : t+1-r≠0 := by linarith only [pt,rate.2]
      rw [(slope t pt).deriv] at der; field_simp [s,pt.ne'] at der
      exact ⟨t,ht,by linarith only [der]⟩
    have py := px.trans xy
    obtain ⟨u,hu,du⟩ := crit x y px xy (vanish x px ex) (vanish y py ey)
    obtain ⟨v,hv,dv⟩ := crit y z py yz (vanish y py ey) (vanish z (py.trans yz) ez)
    have apart := hu.2.trans hv.1
    have prod : (A+B)*(u-v)=0 := by linarith only [du,dv]
    have sum := (mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr apart.ne)
    rw [sum,zero_mul,zero_add] at du
    have aa := (mul_eq_zero.mp du).resolve_right (sub_ne_zero.mpr rate.2.ne')
    have bb : B=0 := by linarith only [aa,sum]
    have ca : a=c := by exact_mod_cast sub_eq_zero.mp aa
    have cb : b=d := by exact_mod_cast sub_eq_zero.mp bb
    exact ⟨by omega,ca,cb⟩
  · intro Δ
    have a : Δ (1/100)<0 := by norm_num [Δ,weight]
    have b : 0<Δ (1/4) := by norm_num [Δ,weight]
    have c : Δ 1<0 := by norm_num [Δ,weight]
    have cont : Continuous Δ := by dsimp [Δ,weight]; fun_prop
    obtain ⟨u,hu,eq⟩ := intermediate_value_Ioo (by norm_num : (1/100:ℝ)≤1/4) cont.continuousOn ⟨a,b⟩
    obtain ⟨v,hv,ev⟩ := intermediate_value_Ioo' (by norm_num : (1/4:ℝ)≤1) cont.continuousOn ⟨c,b⟩
    exact ⟨a,b,c,u,hu,v,hv,eq,ev⟩

end MathlibExt.Probability.ClosedTraceSpeedTies
