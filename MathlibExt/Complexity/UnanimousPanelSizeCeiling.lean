/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Filter Real Set Topology

/-- **Two unanimity increments leave precisely an initial interval of hidden panel sizes.**
Condition each iid binary panel on unanimity. With unfavorable-to-favorable odds
$x<1$ its positive share is $1/(1+x^n)$. Two successive improvements, observed
with a common unknown gain in $(0,1]$, have second-to-first ratio $u$. At that
ratio the largest feasible first improvement falls strictly with the hidden size;
its leading term is $(1-u)u^n$. Consequently every finite initial interval of
positive sizes can be exactly the indistinguishable set, even with bounded gain.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies the independent votes before unanimity
screening. The sharp hidden-size ceiling under a bounded gain is proved here. -/
theorem unanimous_panel_size_ceiling (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
    let A := fun n (x : ℝ) => 1/(1+x^n)
    let D := fun n x => A (n+1) x-A n x
    let fits := fun n d => ∃ x∈Ioo (0:ℝ) 1,∃ g∈Ioc (0:ℝ) 1,g*D n x=d ∧ g*D (n+1) x=u*d
    ∃ C : ℕ → ℝ,StrictAnti C ∧ (∀ n,0<C n) ∧ (∀ n d,fits n d ↔ 0<d ∧ d≤C n) ∧
      Tendsto (fun n => C n/u^n) atTop (𝓝 (1-u)) ∧ ∀ N,∃ d>0,∀ n,(fits n d ↔ n≤N) := by
  intro A D fits; have pu := hu.1; have uu := hu.2
  let h := fun x : ℝ => (u-x)/(1-u*x)
  have denom x (p : x≤1) : 0<1-u*x := by linarith only [mul_le_of_le_one_right pu.le p,uu]
  have anti : StrictAntiOn h (Icc (0:ℝ) 1) := by
    intro x hx y hy xy; apply (div_lt_div_iff₀ (denom y hy.2) (denom x hx.2)).mpr
    have q : 0<1-u^2 := by nlinarith only [mul_pos (sub_pos.mpr uu) (add_pos pu zero_lt_one)]
    nlinarith only [mul_pos (sub_pos.mpr xy) q]
  have unique n x y (px : x∈Icc (0:ℝ) 1) (py : y∈Icc (0:ℝ) 1)
      (a : x^(n+1)=h x) (b : y^(n+1)=h y) : x=y := by
    rcases lt_trichotomy x y with l|e|l
    · exact (absurd (pow_le_pow_left₀ px.1 l.le (n+1)) (by rw [a,b]; exact (anti px py l).not_ge))
    · exact e
    · exact (absurd (pow_le_pow_left₀ py.1 l.le (n+1)) (by rw [a,b]; exact (anti py px l).not_ge))
  have existsR n : ∃ x∈Ioo (0:ℝ) u,x^(n+1)=h x := by
    let f := fun x : ℝ => x^(n+1)*(1-u*x)-(u-x)
    have low : f 0<0 := by simpa [f] using pu
    have hi : 0<f u := by dsimp [f]; simpa using mul_pos (pow_pos pu _) (denom u uu.le)
    obtain ⟨x,hx,e⟩ := intermediate_value_Icc pu.le (f := f) (by dsimp only [f]; fun_prop)
      (show (0:ℝ)∈Icc (f 0) (f u) from ⟨low.le,hi.le⟩)
    have xp := lt_of_le_of_ne hx.1 (fun z => low.ne (z ▸ e))
    have xu := lt_of_le_of_ne hx.2 (fun z => hi.ne' (z ▸ e))
    exact ⟨x,⟨xp,xu⟩,(eq_div_iff (denom _ (xu.trans uu).le).ne').mpr (sub_eq_zero.mp e)⟩
  choose x box root using existsR
  have ok n : x n∈Ioo (0:ℝ) 1 := ⟨(box n).1,(box n).2.trans uu⟩
  have rise : StrictMono x := by
    apply strictMono_nat_of_lt_succ; intro n; by_contra! le
    have prev : (x (n+1))^(n+1)≤(x n)^(n+1) := pow_le_pow_left₀ (ok _).1.le le _
    have fall := mul_lt_of_lt_one_right (pow_pos (ok (n+1)).1 (n+1)) (ok (n+1)).2
    rw [←pow_succ,root (n+1)] at fall; rw [root n] at prev
    exact (fall.trans_le prev).not_ge
      (anti.antitoneOn ⟨(ok _).1.le,(ok _).2.le⟩ ⟨(ok _).1.le,(ok _).2.le⟩ le)
  have gap n y (hy : y∈Ioo (0:ℝ) 1) : D n y=y^n*(1-y)/((1+y^n)*(1+y^(n+1))) := by
    have pos j := (add_pos zero_lt_one (pow_pos hy.1 j)).ne'
    dsimp only [D,A]; field_simp [pos n,pos (n+1)]; rw [pow_succ]; ring
  have positive n y (hy : y∈Ioo (0:ℝ) 1) : 0<D n y := by
    rw [gap _ _ hy]; exact div_pos (mul_pos (pow_pos hy.1 _) (sub_pos.mpr hy.2))
      (mul_pos (add_pos zero_lt_one (pow_pos hy.1 _)) (add_pos zero_lt_one (pow_pos hy.1 _)))
  have ratio n y (hy : y∈Ioo (0:ℝ) 1) : D (n+1) y=u*D n y ↔ y^(n+1)=h y := by
    have py := hy.1; have z j : 0<1+y^j := add_pos zero_lt_one (pow_pos py j)
    rw [gap _ _ hy,gap _ _ hy]; dsimp only [h]; rw [eq_div_iff (denom y hy.2.le).ne']
    have id : (y^(n+1)*(1-y)/((1+y^(n+1))*(1+y^(n+1+1)))-u*(y^n*(1-y)/((1+y^n)*(1+y^(n+1)))))*
        ((1+y^n)*(1+y^(n+1))*(1+y^(n+1+1)))=y^n*(1-y)*(y^(n+1)*(1-u*y)-(u-y)) := by
      field_simp [(z n).ne',(z (n+1)).ne',(z (n+1+1)).ne']; rw [pow_succ y (n+1),pow_succ y n]; ring
    have pos := mul_pos (pow_pos py n) (sub_pos.mpr hy.2)
    have den := mul_pos (mul_pos (z n) (z (n+1))) (z (n+1+1))
    constructor <;> intro e
    · rw [e,sub_self,zero_mul] at id
      exact sub_eq_zero.mp ((mul_eq_zero.mp id.symm).resolve_left pos.ne')
    · rw [e,sub_self,mul_zero] at id
      exact sub_eq_zero.mp ((mul_eq_zero.mp id).resolve_right den.ne')
  let C := fun n => D n (x n)
  have front n : C n=(u-x n)*(1-u*x n)/(u*(1+u)*(1-(x n)^2)) := by
    let y := x n; have py := (ok n).1; have cap := (ok n).2
    have xx : 0<1-(x n)^2 := by nlinarith only [mul_pos (sub_pos.mpr cap) (add_pos py zero_lt_one)]
    have base := (eq_div_iff (denom _ cap.le).ne').mp (root n); rw [pow_succ] at base
    have pow : (x n)^n=(u-x n)/(x n*(1-u*x n)) :=
      (eq_div_iff (mul_pos py (denom _ cap.le)).ne').mpr (by linear_combination base)
    have nr : 1+(x n)^n=u*(1-(x n)^2)/(x n*(1-u*x n)) := by
      apply (eq_div_iff (mul_pos py (denom _ cap.le)).ne').mpr
      linear_combination base
    have nr' : 1+(x n)^(n+1)=(1+u)*(1-x n)/(1-u*x n) := by
      apply (eq_div_iff (denom _ cap.le).ne').mpr
      rw [pow_succ]; linear_combination base
    dsimp only [C]; rw [gap _ _ (ok n),nr,nr',pow]
    field_simp [py.ne',pu.ne',(denom _ cap.le).ne',xx.ne',(sub_pos.mpr cap).ne']
  have down : StrictAnti C := by
    intro j k jk; rw [front,front]; let a := x j; let b := x k; have ab := rise jk
    have sq i : 0<1-(x i)^2 := by
      nlinarith only [mul_pos (sub_pos.mpr (ok i).2) (add_pos (ok i).1 zero_lt_one)]
    apply (div_lt_div_iff₀ (mul_pos (mul_pos pu (add_pos zero_lt_one pu)) (sq k))
      (mul_pos (mul_pos pu (add_pos zero_lt_one pu)) (sq j))).mpr
    have pos : 0<(1-u*x j)*(1-u*x k)+(u-x j)*(u-x k) := add_pos
      (mul_pos (denom _ (ok j).2.le) (denom _ (ok k).2.le))
      (mul_pos (sub_pos.mpr (box j).2) (sub_pos.mpr (box k).2))
    nlinarith only [mul_pos (mul_pos (mul_pos pu (add_pos zero_lt_one pu)) (sub_pos.mpr ab)) pos]
  have fitting n d : fits n d ↔ 0<d ∧ d≤C n := by
    constructor
    · rintro ⟨y,hy,g,hg,one,two⟩; have e : D (n+1) y=u*D n y := by
        apply mul_left_cancel₀ hg.1.ne'; linear_combination two-u*one
      have eq := unique n y (x n) ⟨hy.1.le,hy.2.le⟩ ⟨(ok _).1.le,(ok _).2.le⟩
        ((ratio _ _ hy).mp e) (root n)
      subst y; rw [←one]
      exact ⟨mul_pos hg.1 (positive _ _ (ok n)),
        mul_le_of_le_one_left (positive _ _ (ok n)).le hg.2⟩
    · rintro ⟨pd,le⟩; have pc := positive n _ (ok n)
      refine ⟨x n,ok n,d/C n,⟨div_pos pd pc,(div_le_one pc).mpr le⟩,
        div_mul_cancel₀ _ pc.ne',?_⟩
      rw [(ratio n _ (ok n)).mpr (root n)]; dsimp only [C]; field_simp
  have P0 := tendsto_pow_atTop_nhds_zero_of_lt_one pu.le uu
  have near n : 0≤u-x n ∧ u-x n≤u^(n+1) := by
    have h := (eq_div_iff (denom _ (ok n).2.le).ne').mp (root n)
    refine ⟨(sub_pos.mpr (box n).2).le,h ▸ ?_⟩
    exact (mul_le_of_le_one_right (pow_pos (ok _).1 _).le
      (by nlinarith only [mul_pos pu (ok n).1])).trans
      (pow_le_pow_left₀ (ok _).1.le (box _).2.le _)
  have close : Tendsto x atTop (𝓝 u) := by
    have p1 : Tendsto (fun n : ℕ => u^(n+1)) atTop (𝓝 0) := P0.comp (tendsto_add_atTop_nat 1)
    have lim := squeeze_zero (fun n => (near n).1) (fun n => (near n).2) p1
    simpa only [sub_zero,sub_sub_cancel] using (tendsto_const_nhds (x := u)).sub lim
  have small : Tendsto (fun n : ℕ => (x n)^n) atTop (𝓝 0) := squeeze_zero
    (fun n => (pow_pos (ok n).1 n).le)
    (fun n => pow_le_pow_left₀ (ok _).1.le (box _).2.le _) P0
  have limit : Tendsto (fun n : ℕ => (x n/u)^n) atTop (𝓝 1) := by
    have nz := tendsto_pow_const_mul_const_pow_of_lt_one 1 pu.le uu; simp only [pow_one] at nz
    have lower (n : ℕ) : 1-(n:ℝ)*u^n≤(x n/u)^n := by
      have e := (div_le_iff₀ pu).mpr (show u-x n≤u^n*u by simpa [pow_succ] using (near n).2)
      have d := one_add_mul_le_pow (a := x n/u-1) (by have := div_pos (ok n).1 pu; linarith) n
      have sub : (u-x n)/u=1-x n/u := by field_simp
      rw [sub] at e; rw [show 1+(x n/u-1)=x n/u by ring] at d
      linarith only [d,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) n)]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ tendsto_const_nhds lower
      (fun n => pow_le_one₀ (div_pos (ok n).1 pu).le ((div_le_one pu).mpr (box n).2.le))
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub nz
  refine ⟨C,down,fun n => positive n _ (ok n),fitting,?_,?_⟩
  · have next : Tendsto (fun n : ℕ => (x n)^(n+1)) atTop (𝓝 0) := by
      simpa only [pow_succ,zero_mul] using small.mul close
    have l := (limit.mul ((tendsto_const_nhds (x := (1:ℝ))).sub close)).div
      (((tendsto_const_nhds (x := (1:ℝ))).add small).mul
        ((tendsto_const_nhds (x := (1:ℝ))).add next)) (by norm_num)
    simp only [add_zero,mul_one,one_mul,div_one] at l
    apply l.congr; intro n; dsimp only [C,Pi.div_apply]
    rw [gap _ _ (ok n),div_pow]; ring
  · intro N; refine ⟨C N,positive _ _ (ok _),fun n => ?_⟩; rw [fitting,down.le_iff_ge]
    exact and_iff_right (positive N _ (ok N))

end MathlibExt.Probability
