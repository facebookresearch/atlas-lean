/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Filter Real
open scoped BigOperators Topology

/-- **Alternating two finite conditional means converges geometrically on every common component.**
Let $A,B$ label two partitions of a finite sample space with strictly positive atom weights.
Let $C$ label the components obtained by connecting atoms that share either label. A cycle
averages first within the $A$-cells, then within the $B$-cells. There is a factor $q<1$,
independent of the initial score, such that after $n$ cycles the weighted squared error
from its $C$-conditional mean is at most $q^n$ times the initial error. The forecast
therefore converges to that component mean at each atom.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.17(a), p. 237, asks about conditional-mean forecasts under
information revelation. Geometric convergence under alternating, not nested, partitions is
proved here. -/
theorem alternating_finite_forecasts {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (pos : ∀ i, 0 < p i) (A B C : I → I)
    (comp : ∀ i j, C i = C j ↔ Relation.EqvGen (fun x y => A x = A y ∨ B x = B y) i j) :
    let av := fun (L : I → I) (f : I → ℝ) i => (∑ j with L j=L i,p j*f j)/(∑ j with L j=L i,p j)
    let T := fun f => av B (av A f)
    let E := fun (f : I → ℝ) => ∑ i,p i*(f i)^2
    ∃ q∈Set.Ico (0:ℝ) 1,∀ f : I → ℝ,
      (∀ n,E (T^[n] f-av C f)≤q^n*E (f-av C f)) ∧
        ∀ i,Tendsto (fun n => T^[n] f i) atTop (𝓝 (av C f i)) := by
  classical
  intro av T E
  let same := fun (L : I → I) (f : I → ℝ) => ∀ i j,L i=L j → f i=f j
  let dot := fun (x y : I → ℝ) => ∑ i,p i*(x i*y i)
  let Z := fun x : I → ℝ => ∀ g : I → ℝ,same C g → dot x g=0
  have level L f : same L (av L f) := fun i j e => by dsimp only [av]; rw [e]
  have inherit L (h : ∀ i j,
    L i=L j → C i=C j) g (z : same C g) : same L g := fun i j e => z _ _ (h i j e)
  have cA i j (h : A i=A j) := (comp i j).mpr (Relation.EqvGen.rel _ _ (Or.inl h))
  have cB i j (h : B i=B j) := (comp i j).mpr (Relation.EqvGen.rel _ _ (Or.inr h))
  have common g (a : same A g) (b : same B g) : same C g := by
    intro i j h; replace h := (comp i j).mp h; induction h with
    | rel i j r => exact r.elim (a _ _) (b _ _)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h k => exact h.trans k
  have orth L f g (sg : same L g) : dot (av L f) g=dot f g := by
    let D := fun l => univ.filter (fun i => L i=l)
    have fib l : (∑ i∈D l,p i*(av L f i*g i))=∑ i∈D l,p i*(f i*g i) := by
      by_cases ne : (D l).Nonempty
      · obtain ⟨j,hj⟩ := ne; have hL := (mem_filter.mp hj).2
        have each i (hi : i∈D l) : g i=g j := sg i j ((mem_filter.mp hi).2.trans hL.symm)
        let v := (∑ i∈D l,p i*f i)/(∑ i∈D l,p i)
        have den := sum_pos (fun i _ => pos i) ⟨j,hj⟩
        have left i (hi : i∈D l) : p i*(av L f i*g i)=p i*(v*g j) := by
          rw [each _ hi]; dsimp only [av,v,D]; rw [(mem_filter.mp hi).2]
        have right i (hi : i∈D l) : p i*(f i*g i)=(p i*f i)*g j := by rw [each _ hi]; ring
        rw [sum_congr rfl left,sum_congr rfl right,←sum_mul,←sum_mul]; dsimp only [v]; field_simp
      · simp [not_nonempty_iff_eq_empty.mp ne]
    dsimp only [dot]; rw [←sum_fiberwise_of_maps_to (t := univ) (g := L) (fun _ _ => mem_univ _)]
    conv_rhs => rw [←sum_fiberwise_of_maps_to (t := univ) (g := L) (fun _ _ => mem_univ _)]
    exact sum_congr rfl fun i _ => fib i
  have en f : 0≤E f := sum_nonneg fun i _ => mul_nonneg (pos i).le (sq_nonneg _)
  have zero f : E f=0 ↔ f=0 := by
    constructor
    · intro e; funext i
      have h := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (pos i).le (sq_nonneg (f i)))).mp
        e i (mem_univ i); exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (pos i).ne')
    · rintro rfl; simp [E]
  have gap L f : E f=E (av L f)+E (f-av L f) := by
    have z := orth L f (av L f) (level L f); dsimp only [dot] at z
    dsimp only [E]; rw [←sum_add_distrib]
    have id i : p i*(f i)^2-(p i*(av L f i)^2+p i*((f-av L f) i)^2)=2*(p i*(f i*av L f i)-p i*(av L
      f i*av L f i)) := by dsimp; ring
    apply sub_eq_zero.mp; rw [←sum_sub_distrib]
    simp_rw [id,←mul_sum,sum_sub_distrib,z,sub_self,mul_zero]
  have le L f : E (av L f)≤E f := by linarith only [gap L f,en (f-av L f)]
  have keep L f (z : Z f) (h : ∀ i j,
    L i=L j → C i=C j) : Z (av L f) := fun g sg => (orth _ _ _ (inherit _ h _ sg)).trans (z g sg)
  have res f : Z (f-av C f) := by
    intro g sg; have e := orth C f g sg; dsimp only [dot,Pi.sub_apply]
    simp_rw [sub_mul,mul_sub,sum_sub_distrib]; exact sub_eq_zero.mpr e.symm
  have strict f (z : Z f) (e : E (T f)=E f) : f=0 := by
    have l := le A f; have r := le B (av A f); change E (T f)≤_ at r
    have a := (zero _).mp (show E (f-av A f)=0 by linarith only [gap A f,l,r,
      e]); have aa := sub_eq_zero.mp a
    have u := gap B (av A f); change _=E (T f)+_ at u
    have ez : E (av A f-T f)=0 := by linarith only [u,l,r,e]
    have bb := sub_eq_zero.mp ((zero _).mp ez)
    have sg := common f (aa ▸ level A f) (aa ▸ bb ▸ level B (av A f)); apply (zero f).mp
    simpa only [E,dot,pow_two] using z f sg
  let ball := {f : I → ℝ | E f≤1 ∧ Z f}
  have ce : Continuous E := by dsimp [E]; fun_prop
  have ca L i : Continuous (fun f => av L f i) := by dsimp only [av]; fun_prop
  have ct : Continuous T := continuous_pi fun i => (ca B i).comp (continuous_pi (ca A))
  have compact : IsCompact ball := by
    let R := fun i => 1+1/p i
    have closedZ : IsClosed {f | Z f} := by
      simp only [Z,Set.ofPred_forall]; apply isClosed_iInter; intro g; apply isClosed_iInter
      intro _; apply isClosed_eq _ continuous_const; dsimp only [dot]; fun_prop
    apply (isCompact_Icc (a := fun i => -R i) (b := R)).of_isClosed_subset ((isClosed_le ce
      continuous_const).inter closedZ)
    intro f hf
    have bd i := (single_le_sum (s := univ) (fun j _ => mul_nonneg (pos j).le (sq_nonneg (f j)))
      (mem_univ i)).trans hf.1
    have each i : (f i)^2≤1/p i := (le_div_iff₀ (pos i)).mpr (by linarith only [bd i])
    constructor <;> intro i <;> dsimp only [R] <;> nlinarith only [each i,sq_nonneg (f i-1),
      sq_nonneg (f i+1),one_div_pos.mpr (pos i)]
  have bz : (0 : I → ℝ)∈ball := ⟨by simp [E],fun g _ => by simp [dot]⟩
  obtain ⟨v,hv,top⟩ := compact.exists_isMaxOn ⟨_,bz⟩ (ce.comp ct).continuousOn
  let q := E (T v); have less : q<1 := by
    by_contra! bad; have l := (le B (av A v)).trans (le A v); change q≤E v at l
    have e : q=E v := le_antisymm l (hv.1.trans bad); have id := strict v hv.2 e
    dsimp only [q] at bad; rw [id] at bad; simp [T,av,E] at bad; linarith
  have scale L (a : ℝ) f : av L (a • f)=a • av L f := by
    funext i; dsimp only [av,Pi.smul_apply,smul_eq_mul]; simp_rw [mul_left_comm _ a,←mul_sum]; ring
  have norm (a : ℝ) f : E (a • f)=a^2*E f := by
    dsimp only [E,Pi.smul_apply,smul_eq_mul]; simp_rw [mul_pow,mul_left_comm _ (a^2),←mul_sum]
  have bound f (zf : Z f) : E (T f)≤q*E f := by
    by_cases e : E f=0
    · rw [(zero _).mp e]; simp [T,av,E]
    let s := (sqrt (E f))⁻¹
    have ps : 0<s := inv_pos.mpr (sqrt_pos.mpr ((en f).lt_of_ne (Ne.symm e)))
    have val : s^2*E f=1 := by dsimp only [s]; rw [inv_pow,sq_sqrt (en f),inv_mul_cancel₀ e]
    have bs : s • f∈ball := by
      refine ⟨by rw [norm,val],?_⟩; intro g sg
      have cell i : p i*(((s • f) i)*g i)=s*(p i*(f i*g i)) := by dsimp; ring
      dsimp only [dot]; simp_rw [cell,←mul_sum]; change s*dot f g=0; rw [zf g sg,mul_zero]
    have r := top bs; change E (av B (av A (s • f)))≤q at r; rw [scale,scale,norm] at r
    apply le_of_mul_le_mul_left (a := s^2) _ (sq_pos_of_pos ps)
    nlinarith only [r,congrArg (q*·) val]
  have diff L f g (sg : same L g) : av L (f-g)=av L f-g := by
    funext i; let D := univ.filter (fun j => L j=L i)
    have den := sum_pos (fun j _ => pos j) (show D.Nonempty from ⟨i,by simp [D]⟩)
    have each j (h : j∈D) : p j*((f-g) j)=p j*f j-p j*g i := by
      dsimp; rw [sg j i (mem_filter.mp h).2]; ring
    change (∑ j∈D,p j*((f-g) j))/(∑ j∈D,p j)=(∑ j∈D,p j*f j)/(∑ j∈D,p j)-g i
    rw [sum_congr rfl each,sum_sub_distrib,←sum_mul]; field_simp
  refine ⟨q,⟨en _,less⟩,?_⟩; intro f; let g := av C f
  have iter n : Z (T^[n] f-g) ∧ E (T^[n] f-g)≤q^n*E (f-g) := by
    induction n with
    | zero => simpa using And.intro (res f) (le_refl (E (f-g)))
    | succ n ih =>
      rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
      have id : T (T^[n] f-g)=T (T^[n] f)-g := by
        dsimp only [T]
        rw [diff _ _ _ (inherit A cA g (level C f)),diff _ _ _ (inherit B cB g (level C f))]
      rw [←id]
      exact ⟨keep B _ (keep A _ ih.1 cA) cB,
        (bound _ ih.1).trans (mul_le_mul_of_nonneg_left ih.2 (en _))⟩
  refine ⟨fun n => (iter n).2,?_⟩; intro i
  have lim : Tendsto (fun n => E (T^[n] f-g)) atTop (𝓝 0) := squeeze_zero (fun _ => en _) (fun n =>
    (iter n).2) (by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (en _) less).mul_const (E (f-g)))
  have point n : (T^[n] f i-g i)^2≤E (T^[n] f-g)/p i := by
    apply (le_div_iff₀ (pos i)).mpr; rw [mul_comm]
    exact single_le_sum (s := univ) (fun j _ => mul_nonneg (pos j).le
      (sq_nonneg ((T^[n] f-g) j))) (mem_univ i)
  have div := lim.div_const (p i)
  have sm := squeeze_zero (fun n => sq_nonneg (T^[n] f i-g i)) point (by simpa using div)
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa [Function.comp_def,Real.dist_eq,Real.sqrt_sq_eq_abs,
    g] using Real.continuous_sqrt.continuousAt.tendsto.comp sm

end MathlibExt.Probability
