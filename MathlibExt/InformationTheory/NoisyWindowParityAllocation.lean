/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace InformationTheory

private noncomputable def readEdge (h u : ℝ) : ℝ :=
  let e := (1-h)/2
  |(1-e)*u + e*(u^2-u)| + |e*u + (1-e)*(u^2-u)|

private theorem readEdge_eq {h u : ℝ} (hp : 0 < h) (hu : h < 1) (up : 0 < u) :
    readEdge h u = u*max u (h*(2-u)) := by
  unfold readEdge; dsimp only
  have pos : 0≤(1-(1-h)/2)*u+(1-h)/2*(u^2-u) := by
    nlinarith [mul_pos hp up,mul_nonneg (sub_pos.mpr hu).le (sq_nonneg u)]
  rw [abs_of_nonneg pos]; by_cases e : u≤h*(2-u)
  · rw [max_eq_right e,abs_of_nonpos]
    · ring
    · nlinarith [mul_le_mul_of_nonneg_left e up.le]
  · rw [max_eq_left (le_of_not_ge e),abs_of_nonneg]
    · ring
    · nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge e) up.le]

private theorem phase_gap {u v t : ℝ} (up : 0 < u) (vp : 0 < v) (tp : 0 < t)
    (total : u * v = t ^ 2) :
    0≤u+v-2*t ∧ (u+v=2*t ↔ u=v) := by
  constructor
  · by_contra! bad; nlinarith [mul_pos (show 0<2*t-(u+v) by linarith)
      (show 0<2*t+(u+v) by positivity),sq_nonneg (u-v)]
  constructor
  · intro e; by_contra h
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h),congrArg (fun x : ℝ => x^2) e]
  · rintro rfl
    have e := (mul_self_inj_of_nonneg up.le tp.le).mp (by nlinarith only [total])
    linarith

private theorem max_hits {a b m : ℝ} (ha : a ≤ m) (hb : b ≤ m) :
    max a b=m ↔ a=m ∨ b=m := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; constructor
    · exact Or.inr
    · rintro (e|e) <;> linarith
  · rw [max_eq_left h]; constructor
    · exact Or.inl
    · rintro (e|e) <;> linarith

/-- **Optimal split of a product of two edge functions at a fixed product.**
Let $0<h<1$, $e=(1-h)/2$ and $\mathrm{edge}(x)=|(1-e)x+e(x^2-x)|+|ex+(1-e)(x^2-x)|$. For
$0<u,v\le1$ with $uv=t^2$ and $t>0$, the product $\mathrm{edge}(u)\,\mathrm{edge}(v)$ is at most
$t^2M$, where $M$ is the largest of $t^2$, $h(2-t^2)$ and $h^2(2-t)^2$. Equality holds exactly
when $t^2=M$, or when $u=1$ or $v=1$ and $h(2-t^2)=M$, or when $u=v$ and $h^2(2-t)^2=M$.

Read as an inference task: if $u,v$ are the empty probabilities of two independent Poisson counts,
each occupancy bit is flipped independently with chance $e$, and one guesses the parity of the
total count, then $\mathrm{edge}(u)\,\mathrm{edge}(v)$ is twice the best success probability minus
one; that identification is not proved here, and the theorem concerns the formula.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, Exercise I.12, p. 177, for the Poisson count law, and §7.3, p. 122, for testing.
Proved here: the envelope and all maximizing splits for this formula.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem noisy_window_parity_allocation {h t u v : ℝ} (hp : 0 < h) (hu : h < 1)
    (tp : 0 < t) (up : 0 < u) (ub : u ≤ 1) (vp : 0 < v) (vb : v ≤ 1)
    (total : u * v = t ^ 2) :
    let e := (1-h)/2
    let edge := fun x : ℝ => |(1-e)*x+e*(x^2-x)|+|e*x+(1-e)*(x^2-x)|
    let T := t^2; let E := h*(2-T); let S := h^2*(2-t)^2
    let M := max T (max E S)
    edge u * edge v ≤ T*M ∧ (edge u * edge v = T*M ↔
      T=M ∨ ((u=1 ∨ v=1) ∧ E=M) ∨ (u=v ∧ S=M)) := by
  let T := t^2; let E := h*(2-T); let S := h^2*(2-t)^2; let M := max T (max E S)
  let G := max u (h*(2-u))*max v (h*(2-v))
  have zT : T≤M := le_max_left _ _
  have zE : E≤M := (le_max_left _ _).trans (le_max_right _ _)
  have zS : S≤M := (le_max_right _ _).trans (le_max_right _ _)
  have E1 : u*(h*(2-v)) = E-2*h*(1-u) := by dsimp [E,T]; rw [← total]; ring
  have E2 : h*(2-u)*v = E-2*h*(1-v) := by dsimp [E,T]; rw [← total]; ring
  obtain ⟨s1,iffS⟩ := phase_gap up vp tp total
  have S1 : h*(2-u)*(h*(2-v)) = S-2*h^2*(u+v-2*t) := by
    dsimp [S]; linear_combination h^2*total
  have A := mul_nonneg (by positivity : 0≤2*h) (sub_nonneg.mpr ub)
  have B := mul_nonneg (by positivity : 0≤2*h) (sub_nonneg.mpr vb)
  have C := mul_nonneg (by positivity : 0≤2*h^2) s1
  have mx : G = max T (max (u*(h*(2-v))) (max (h*(2-u)*v) (h*(2-u)*(h*(2-v))))) := by
    dsimp [G,T]; rw [← total]
    have lp : 0≤h*(2-u) := mul_nonneg hp.le (by linarith)
    have rp : 0≤max v (h*(2-v)) := vp.le.trans (le_max_left _ _)
    rw [max_mul_of_nonneg _ _ rp,mul_max_of_nonneg _ _ up.le,mul_max_of_nonneg _ _ lp,max_assoc]
  have h1 : u*(h*(2-v))≤M := by linarith only [E1,A,zE]
  have h2 : h*(2-u)*v≤M := by linarith only [E2,B,zE]
  have h3 : h*(2-u)*(h*(2-v))≤M := by linarith only [S1,C,zS]
  have upper : G≤M := by rw [mx]; exact max_le zT (max_le h1 (max_le h2 h3))
  have eqn : readEdge h u*readEdge h v=T*G := by
    rw [readEdge_eq hp hu up,readEdge_eq hp hu vp]; dsimp [T,G]; rw [← total]; ring
  change readEdge h u*readEdge h v≤T*M ∧ (readEdge h u*readEdge h v=T*M ↔ _)
  have Tpos : 0<T := sq_pos_of_pos tp
  rw [eqn]; refine ⟨mul_le_mul_of_nonneg_left upper Tpos.le, ?_⟩
  rw [mul_right_inj' Tpos.ne',mx]; change _ ↔ T=M ∨ ((u=1 ∨ v=1) ∧ E=M) ∨ (u=v ∧ S=M)
  have e1 : u*(h*(2-v))=M ↔ u=1 ∧ E=M := by
    rw [E1]; constructor
    · intro he; have zero : 2*h*(1-u)=0 := by linarith only [A,he,zE]
      have eu : u=1 := by
        have e := (mul_eq_zero.mp zero).resolve_left (mul_ne_zero (by norm_num) hp.ne')
        linarith only [e]
      exact ⟨eu,by linarith only [he,zero]⟩
    · rintro ⟨eu,ee⟩; rw [eu,ee]; ring
  have e2 : h*(2-u)*v=M ↔ v=1 ∧ E=M := by
    rw [E2]; constructor
    · intro he; have zero : 2*h*(1-v)=0 := by linarith only [B,he,zE]
      have ev : v=1 := by
        have e := (mul_eq_zero.mp zero).resolve_left (mul_ne_zero (by norm_num) hp.ne')
        linarith only [e]
      exact ⟨ev,by linarith only [he,zero]⟩
    · rintro ⟨ev,ee⟩; rw [ev,ee]; ring
  have ss : h*(2-u)*(h*(2-v))=M ↔ u=v ∧ S=M := by
    rw [S1]; constructor
    · intro he; have zero : 2*h^2*(u+v-2*t)=0 := by linarith only [C,he,zS]
      have es : u+v=2*t := by simpa [hp.ne',sub_eq_zero] using zero
      exact ⟨iffS.mp es,by linarith only [he,zero]⟩
    · rintro ⟨ev,es⟩; rw [iffS.mpr ev,es]; ring
  rw [max_hits zT (max_le h1 (max_le h2 h3)),max_hits h1 (max_le h2 h3),max_hits h2 h3,
    e1,e2,ss]
  constructor
  · rintro (e|⟨u1,e⟩|⟨v1,e⟩|e)
    · exact Or.inl e
    · exact Or.inr (Or.inl ⟨Or.inl u1,e⟩)
    · exact Or.inr (Or.inl ⟨Or.inr v1,e⟩)
    · exact Or.inr (Or.inr e)
  · rintro (e|⟨u1|v1,e⟩|e)
    · exact Or.inl e
    · exact Or.inr (Or.inl ⟨u1,e⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨v1,e⟩))
    · exact Or.inr (Or.inr (Or.inr e))

end InformationTheory
