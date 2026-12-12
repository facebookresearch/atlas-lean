/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **The two-spin product variational fit breaks symmetry exactly above unit coupling.**
For spin means $u,v\in[-1,1]$ the objective is the sum of their binary entropies in nats
plus $Juv$, with $J>0$. For $J\le1$ only $(0,0)$ maximizes. For $J>1$ the only maximizing
pairs are $(m,m)$ and $(-m,-m)$, where $m$ is the unique root in $(0,1)$ of
$\log(1+m)-\log(1-m)=2Jm$. Deterministic marginal spins are allowed as competitors.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 10.49 and Exercise 10.22(c), p. 320, discuss entropy for cube
densities. The two-spin product variational phase diagram is proved here. -/
theorem two_spin_product_phase (J : ℝ) (pJ : 0 < J) :
    let H := fun u : ℝ => binEntropy ((1+u)/2)
    let V := fun u v : ℝ => H u+H v+J*u*v
    let maxAt := fun u v => u∈Icc (-1:ℝ) 1 ∧ v∈Icc (-1:ℝ) 1 ∧
      ∀ x∈Icc (-1:ℝ) 1,∀ y∈Icc (-1:ℝ) 1,V x y≤V u v
    let eqn := fun u : ℝ => log (1+u)-log (1-u)=2*J*u
    (J≤1 → ∀ u v,maxAt u v ↔ u=0 ∧ v=0) ∧ (1<J → ∃ m∈Ioo (0:ℝ) 1,eqn m ∧
      (∀ z∈Ioo (0:ℝ) 1,eqn z → z=m) ∧ ∀ u v,maxAt u v ↔ u=v ∧ |u|=m) := by
  intro H V maxAt eqn
  let F := fun u => V u u
  let G := fun u : ℝ => log (1+u)-log (1-u)-2*J*u
  have even u : F (-u)=F u := by
    dsimp only [F,V,H]; rw [show (1+-u)/2=1-(1+u)/2 by ring,binEntropy_one_sub]; ring
  have liftAbs u : F |u|=F u := by
    rcases le_or_gt 0 u with h|h <;> simp [abs_of_nonneg,abs_of_neg,h,even]
  have contF : Continuous F := by dsimp only [F,V,H]; fun_prop
  have contG b (hb : b<1) : ContinuousOn G (Icc 0 b) := by
    intro x hx; dsimp only [G]
    fun_prop (disch := first | positivity | linarith only [hx.1,hx.2,hb])
  have dG x (hx : x∈Ioo (0:ℝ) 1) : HasDerivAt G (2/(1-x^2)-2*J) x := by
    have p : 0<1+x := by linarith only [hx.1]
    have r : 0<1-x := sub_pos.mpr hx.2
    convert ((((hasDerivAt_id x).const_add 1).log p.ne').sub
      (((hasDerivAt_id x).const_sub 1).log r.ne')).sub
      ((hasDerivAt_id x).const_mul (2*J)) using 1 <;>
      first | rfl | (dsimp; field_simp [(show 1-x^2=(1+x)*(1-x) by ring),
        p.ne',r.ne']; ring)
  have dF x (hx : x∈Ioo (0:ℝ) 1) : HasDerivAt F (-(G x)) x := by
    have p : 0<(1+x)/2 := by linarith only [hx.1]
    have r : (1+x)/2<1 := by linarith only [hx.2]
    have arg : HasDerivAt (fun z : ℝ => (1+z)/2) (1/2) x := by
      simpa using (((hasDerivAt_id x).const_add 1).div_const 2)
    have ent := (hasDerivAt_binEntropy p.ne' r.ne).comp x arg
    convert (ent.add ent).add (((hasDerivAt_id x).const_mul J).mul (hasDerivAt_id x)) using 1 <;>
      first | rfl | (dsimp [G]; rw [show 1-(1+x)/2=(1-x)/2 by ring,
        log_div (by linarith only [hx.2]) (by norm_num),
        log_div (by linarith only [hx.1]) (by norm_num)]; ring)
  have gz : G 0=0 := by simp [G]
  have dpos x (hx : x∈Ioo (0:ℝ) 1) : 0<1-x^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hx.2) (show 0<1+x by linarith only [hx.1])]
  have classify m (hm : m∈Icc (0:ℝ) 1) (top : ∀ x∈Icc (0:ℝ) 1,F x≤F m ∧ (F x=F m ↔ x=m)) :
      ∀ u v,maxAt u v ↔ u=v ∧ |u|=m := by
    have bound x (h : x∈Icc (-1:ℝ) 1) := top |x|
      (show |x|∈Icc (0:ℝ) 1 from ⟨abs_nonneg _,abs_le.mpr h⟩)
    have rel u v : 2*V u v=F u+F v-J*(u-v)^2 := by dsimp only [V,F]; ring
    have lim u v (hu : u∈Icc (-1:ℝ) 1) (hv : v∈Icc (-1:ℝ) 1) : V u v≤F m := by
      have l := (bound u hu).1; have r := (bound v hv).1; rw [liftAbs] at l r
      nlinarith only [l,r,rel u v,mul_nonneg pJ.le (sq_nonneg (u-v))]
    intro u v; constructor
    · rintro ⟨hu,hv,best⟩; have mem : m∈Icc (-1:ℝ) 1 := ⟨by linarith only [hm.1],hm.2⟩
      have e : V u v=F m := le_antisymm (lim u v hu hv) (best m mem m mem)
      have uv : u=v := by
        by_contra ne; have l := (bound u hu).1; have r := (bound v hv).1
        rw [liftAbs] at l r
        nlinarith only [e,l,r,rel u v,mul_pos pJ (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
      exact ⟨uv,(bound u hu).2.mp (by rw [liftAbs]; simpa only [←uv,F] using e)⟩
    · rintro ⟨rfl,eq⟩; have mem := abs_le.mp (eq.trans_le hm.2); refine ⟨mem,mem,?_⟩
      intro x hx y hy; change V x y≤F _; rw [←liftAbs,eq]; exact lim x y hx hy
  constructor
  · intro low; have neg x (hx : x∈Ioo (0:ℝ) 1) : 0<G x := by
      have inc : StrictMonoOn G (Icc 0 x) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc ..) (contG _ hx.2)
        intro z hz; rw [interior_Icc] at hz
        have u : z∈Ioo (0:ℝ) 1 := ⟨hz.1,hz.2.trans hx.2⟩; rw [(dG z u).deriv]
        apply sub_pos.mpr; apply (lt_div_iff₀ (dpos z u)).mpr
        nlinarith only [low,mul_pos pJ (sq_pos_of_pos hz.1)]
      simpa only [gz] using inc (left_mem_Icc.mpr hx.1.le) (right_mem_Icc.mpr hx.1.le) hx.1
    have ant : StrictAntiOn F (Icc 0 1) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc ..) contF.continuousOn
      intro z hz; rw [interior_Icc] at hz; rw [(dF z hz).deriv]
      exact neg_neg_of_pos (neg z hz)
    have one := classify 0 (by norm_num)
      (fun x hx => ⟨ant.antitoneOn (by norm_num) hx hx.1,(ant.injOn.eq_iff hx (by norm_num))⟩)
    intro u v; rw [one,abs_eq_zero]; aesop
  · intro high; let k := sqrt (1-1/J)
    have ks : k^2=1-1/J := sq_sqrt (by rw [sub_nonneg]; exact (div_le_one pJ).mpr high.le)
    have pk : 0<k := sqrt_pos.mpr (sub_pos.mpr ((div_lt_one pJ).mpr high))
    have k1 : k<1 := by nlinarith only [ks,div_pos zero_lt_one pJ]
    have kj : J*k^2=J-1 := by rw [ks]; field_simp
    have down : StrictAntiOn G (Icc 0 k) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc ..) (contG _ k1)
      intro z hz; rw [interior_Icc] at hz
      have u : z∈Ioo (0:ℝ) 1 := ⟨hz.1,hz.2.trans k1⟩; rw [(dG z u).deriv]
      apply sub_neg.mpr; apply (div_lt_iff₀ (dpos _ u)).mpr
      nlinarith only [kj,mul_pos pJ (mul_pos (sub_pos.mpr hz.2) (add_pos pk hz.1))]
    have up : StrictMonoOn G (Ico k 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Ico ..) _; swap
      · intro z hz; dsimp only [G]
        fun_prop (disch := first | positivity | linarith only [hz.1,hz.2,pk])
      intro z hz; rw [interior_Ico] at hz; have u : z∈Ioo (0:ℝ) 1 := ⟨pk.trans hz.1,hz.2⟩
      rw [(dG z u).deriv]; apply sub_pos.mpr; apply (lt_div_iff₀ (dpos _ u)).mpr
      nlinarith only [kj,mul_pos pJ (mul_pos (sub_pos.mpr hz.1) (add_pos pk u.1))]
    have below z (pz : 0<z) (zl : z≤k) : G z<0 := by
      simpa only [gz] using down (left_mem_Icc.mpr pk.le) ⟨pz.le,zl⟩ pz
    let v := 1-exp (-(2*J+1)); have v1 : v<1 := by dsimp [v]; linarith only [exp_pos (-(2*J+1))]
    have vp : 0<v := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith only [pJ]))
    have gv : 0<G v := by
      dsimp only [G]; rw [show 1-v=exp (-(2*J+1)) by dsimp [v]; ring,log_exp]
      nlinarith only [log_nonneg (show 1≤1+v by linarith only [vp]),
        mul_pos pJ (sub_pos.mpr v1)]
    have kv : k<v := lt_of_not_ge (fun e => (below v vp e).not_gt gv)
    obtain ⟨m,hm,root⟩ := intermediate_value_Icc kv.le
      ((contG v v1).mono (Icc_subset_Icc_left pk.le))
      (show (0:ℝ)∈Icc (G k) (G v) from ⟨(below k pk le_rfl).le,gv.le⟩)
    have km : k<m := lt_of_le_of_ne hm.1 (fun e => (below k pk le_rfl).ne (e ▸ root))
    have pm := pk.trans km; have m1 := hm.2.trans_lt v1
    have l z (pz : 0<z) (zm : z<m) : G z<0 := by
      rcases le_or_gt z k with h|h
      · exact below z pz h
      · simpa only [root] using up ⟨h.le,zm.trans m1⟩ ⟨km.le,m1⟩ zm
    have r z (mz : m<z) (z1 : z<1) : 0<G z := by
      simpa only [root] using up ⟨km.le,m1⟩ ⟨(km.trans mz).le,z1⟩ mz
    have inc : StrictMonoOn F (Icc 0 m) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc ..) contF.continuousOn
      intro z hz; rw [interior_Icc] at hz
      rw [(dF _ ⟨hz.1,hz.2.trans m1⟩).deriv]; exact neg_pos.mpr (l _ hz.1 hz.2)
    have dec : StrictAntiOn F (Icc m 1) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc ..) contF.continuousOn
      intro z hz; rw [interior_Icc] at hz
      rw [(dF _ ⟨pm.trans hz.1,hz.2⟩).deriv]; exact neg_neg_of_pos (r _ hz.1 hz.2)
    refine ⟨m,⟨pm,m1⟩,sub_eq_zero.mp root,?_,classify m ⟨pm.le,m1.le⟩ ?_⟩
    · intro z hz ez; have e : G z=0 := sub_eq_zero.mpr ez
      rcases lt_trichotomy z m with h|h|h
      · exact False.elim ((l _ hz.1 h).ne e)
      · exact h
      · exact False.elim ((r _ h hz.2).ne' e)
    · intro z hz; by_cases e : z=m
      · simp [e]
      · have lt : F z<F m := by
          rcases lt_or_gt_of_ne e with h|h
          · exact inc ⟨hz.1,h.le⟩ ⟨pm.le,le_rfl⟩ h
          · exact dec ⟨le_rfl,m1.le⟩ ⟨h.le,hz.2⟩ h
        exact ⟨lt.le,iff_of_false lt.ne e⟩

end MathlibExt.Probability
