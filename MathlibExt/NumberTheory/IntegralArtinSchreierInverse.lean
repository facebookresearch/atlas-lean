/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic

namespace MetaMathlibExt
open PowerSeries PowerSeries.WithPiTopology Filter Topology
open scoped PowerSeries LaurentSeries PowerSeries.WithPiTopology
variable {k : Type*} [Field k] [TopologicalSpace k] [DiscreteTopology k] (p : ℕ)
    [Fact p.Prime] [CharP k p]
local notation "O" => PowerSeries k
local notation "𝔪" => Submodule.toAddSubgroup (RingHom.ker (PowerSeries.constantCoeff (R:=k)))

private lemma inverse_sum (g : O) (hg : g.constantCoeff = 0) :
    ∃ h : O, h.constantCoeff=0 ∧ h^p-h=g ∧ HasSum (fun j : ℕ ↦ -(g^(p^j))) h := by
  have seriesChar : CharP O p := charP_of_injective_ringHom PowerSeries.C_injective p
  let F := frobenius O p
  let term (j : ℕ) := g^(p^j)
  have sum : Summable term := summable_of_tendsto_order_atTop_nhds_top k (by
    rw [ENat.tendsto_nhds_top_iff_natCast_lt]
    intro n; filter_upwards [eventually_gt_atTop n] with j hj
    have lt : n < p^j := hj.trans_le (Nat.le_of_lt (Nat.lt_pow_self (Fact.out : p.Prime).one_lt))
    exact lt_of_lt_of_le (by exact_mod_cast lt) (le_order_pow_of_constantCoeff_eq_zero _ hg))
  have cont : Continuous F := (continuous_id (X:=O)).pow p
  let s := ∑' j, term j
  have shift : HasSum (fun j ↦ term (j+1)) (F s) := by
    convert sum.hasSum.map F.toAddMonoidHom cont using 1
    funext j; change g^(p^(j+1))=(g^(p^j))^p; rw [pow_succ,pow_mul]
  have rel := sum.tsum_eq_zero_add
  change s=term 0+∑' j, term (j+1) at rel
  rw [shift.tsum_eq] at rel; change s=g^(p^0)+s^p at rel; simp only [pow_zero,pow_one] at rel
  refine ⟨-s, ?_, ?_, sum.hasSum.neg⟩
  · have z := sum.hasSum.map (PowerSeries.constantCoeff (R:=k)).toAddMonoidHom
      (continuous_constantCoeff k)
    have zz : HasSum (fun _ : ℕ ↦ (0:k)) (s.constantCoeff) := by
      have hh (n : ℕ) : constantCoeff (term n)=0 := by
        change constantCoeff (g^(p^n))=0
        rw [map_pow,hg,zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
      change HasSum (fun j ↦ constantCoeff (term j)) (constantCoeff s) at z
      simpa only [hh] using z
    rw [map_neg,zz.unique hasSum_zero,neg_zero]
  · change F (-s)- -s=g; rw [map_neg]; change -s^p- -s=g; linear_combination rel

omit [CharP k p] in
private lemma zero_only (g : O) (hg : g.constantCoeff = 0) (eq : g ^ p = g) : g=0 := by
  have h := (isTopologicallyNilpotent_of_constantCoeff_zero hg).comp
    (pow_right_strictMono₀ (Fact.out : p.Prime).one_lt).tendsto_atTop
  have pow (j : ℕ) : g^(p^j)=g := by induction j with
                                      | zero => simp
                                      | succ j ih => rw [pow_succ,pow_mul,ih,eq]
  simpa [Function.comp_def,pow] using h

omit [TopologicalSpace k] [DiscreteTopology k] [CharP k p] in
private lemma integral_solution (h : k⸨X⸩) (f : O) (eq : h ^ p - h = (f : k⸨X⸩)) :
    ∃ u : O, (u:k⸨X⸩)=h := by
  apply (LaurentSeries.val_le_one_iff_eq_coe k h).mp
  by_contra! big
  have lt : Valued.v h < Valued.v (h^p) := by
    rw [map_pow]; simpa using pow_lt_pow_right₀ big (Fact.out : p.Prime).one_lt
  have small := (LaurentSeries.val_le_one_iff_eq_coe k (f:k⸨X⸩)).mpr ⟨f,rfl⟩
  rw [←eq,Valuation.map_sub_eq_of_lt_left _ lt] at small
  exact (not_lt_of_ge small) (big.trans lt)

/-- **Artin–Schreier has an explicit inverse on the maximal ideal of formal power series.**
Let $k$ be a field of characteristic $p>0$, not necessarily perfect. If $f\in k[[t]]$ and $h\in
k((t))$ satisfy $h^p-h=f$, then $h\in k[[t]]$. On $tk[[t]]$ the map $h\mapsto h^p-h$ is an additive
bijection with inverse $f\mapsto-\sum_{j\ge0}f^{p^j}$. For general $f$ and each $c\in k$,
$c^p-c=f(0)$ holds exactly when there is a unique $h\in k[[t]]$ with $h^p-h=f$ and $h(0)=c$.

Source: posed as an exercise in Brian Conrad, Math 249B, Homework 4, Exercise 5(i–ii), p. 2,
<https://math.stanford.edu/~conrad/249BW09Page/homework/hmwk4.pdf#page=2>. The inverse
formula is suggested in the exercise; the bijection and the description of all solutions are
derived here. -/
public theorem integral_artin_schreier_inverse :
    (∃ E : 𝔪 ≃+ 𝔪, (∀ h, (E h : O)=(h:O)^p-h) ∧
      ∀ g : 𝔪, HasSum (fun j : ℕ ↦ -((g:O)^(p^j))) ((E.symm g):O)) ∧
    ∀ f : O, (∀ h : k⸨X⸩, h^p-h=(f:k⸨X⸩) → ∃ u : O, (u:k⸨X⸩)=h) ∧
      ∀ c : k, c^p-c=f.constantCoeff ↔ ∃! h : O, h^p-h=f ∧ h.constantCoeff=c := by
  classical
  have seriesChar : CharP O p := charP_of_injective_ringHom PowerSeries.C_injective p
  let F := frobenius O p
  let T : 𝔪 →+ 𝔪 :=
    { toFun h := ⟨F h-h, by
        change ((h:O)^p-(h:O)).constantCoeff=0
        rw [map_sub,map_pow,show (h:O).constantCoeff=0 from h.2,
          zero_pow (Fact.out : p.Prime).ne_zero,sub_zero]⟩
      map_zero' := Subtype.ext (by change F 0-0=0; rw [map_zero,sub_zero])
      map_add' x y := Subtype.ext (by
        change F ((x:O)+(y:O))-((x:O)+(y:O))=(F x-x)+(F y-y); rw [map_add]; abel) }
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero _).mpr; intro x hx; apply Subtype.ext
    exact zero_only p x.val x.2 (sub_eq_zero.mp (congrArg Subtype.val hx))
  have sur : Function.Surjective T := by
    intro g; obtain ⟨h,h0,eq,-⟩ := inverse_sum p g.val g.2; exact ⟨⟨h,h0⟩,Subtype.ext eq⟩
  let E := AddEquiv.ofBijective T ⟨inj,sur⟩
  refine ⟨⟨E,fun _ ↦ rfl,?_⟩,?_⟩
  · intro g; obtain ⟨h,h0,eq,sm⟩ := inverse_sum p g.val g.2
    have id : E ⟨h,h0⟩=g := Subtype.ext eq; have eqv := congrArg E.symm id
    rw [E.symm_apply_apply] at eqv; simpa only [←eqv] using sm
  · intro f; refine ⟨fun h ↦ integral_solution p h f,fun c ↦ ⟨?_,?_⟩⟩
    · intro hc
      let g := f-PowerSeries.C f.constantCoeff
      have g0 : g.constantCoeff=0 := by simp [g]
      obtain ⟨h,h0,eq,-⟩ := inverse_sum p g g0
      refine ⟨h+PowerSeries.C c,⟨?_,by simp [h0]⟩,?_⟩
      · rw [add_pow_char,←map_pow]; change h^p+PowerSeries.C (c^p)-(h+PowerSeries.C c)=f
        have e := congrArg (PowerSeries.C (R:=k)) hc; rw [map_sub] at e
        dsimp [g] at eq; linear_combination eq+e
      · rintro y ⟨hy,cc⟩; apply sub_eq_zero.mp; apply zero_only p
        · simp [cc,h0]
        · rw [sub_pow_char,add_pow_char,←map_pow]
          have e := congrArg (PowerSeries.C (R:=k)) hc; rw [map_sub] at e
          dsimp [g] at eq; linear_combination hy-eq-e
    · rintro ⟨h,⟨eq,cc⟩,-⟩; have z := congrArg (PowerSeries.constantCoeff (R:=k)) eq
      simpa only [map_sub,map_pow,cc] using z

end MetaMathlibExt
