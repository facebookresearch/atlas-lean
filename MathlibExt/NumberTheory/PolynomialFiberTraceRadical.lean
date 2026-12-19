/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

namespace MetaMathlibExt
noncomputable section
open Polynomial AdjoinRoot Algebra
variable {k : Type*} [Field k]
private abbrev A (f : k[X]) := AdjoinRoot f
private def kill (f x : k[X]) := ∀ y : A f, trace k (A f) (mk f x * y) = 0
private def proj {f g : k[X]} (h : g ∣ f) := algHomOfDvd k f g h
private lemma projMk {f g : k[X]} (h : g ∣ f) (x : k[X]) : proj h (mk f x) = mk g x := by
  rw [← aeval_eq,← aeval_algHom_apply]; simp [proj,aeval_eq]
private lemma projSurj {f g : k[X]} (h : g ∣ f) : Function.Surjective (proj h) := by
  intro b; obtain ⟨x,rfl⟩ := mk_surjective b; exact ⟨_,projMk h x⟩
private lemma rk {f : k[X]} (h : f ≠ 0) : Module.finrank k (A f) = f.natDegree :=
    (powerBasis h).finrank

private lemma primary [PerfectField k] {g : k[X]} (hg : Irreducible g) (e : ℕ)
    (he : e ≠ 0) (x : k[X]) :
    kill (g ^ e) x ↔ (e : k) = 0 ∨ g ∣ x := by
  classical
  let irreducibleTraceFiber : Fact (Irreducible g) := ⟨hg⟩
  let B := A (g^e); let L := A g
  let q : B →ₐ[k] L := proj (dvd_pow_self g he)
  have qs : Function.Surjective q := projSurj _
  let N := RingHom.ker q.toRingHom
  have kerEq : N=Ideal.span {mk (g^e) g} := by
    ext z; obtain ⟨b,rfl⟩ := mk_surjective z
    change q (mk _ b)=0 ↔ _; rw [show q (mk _ b)=mk g b from projMk _ b,mk_eq_zero]
    constructor
    · rintro ⟨c,rfl⟩; exact Ideal.mem_span_singleton.mpr ⟨mk _ c,map_mul ..⟩
    · intro z; obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp z
      have h := congrArg q hc
      rw [map_mul,show q (mk _ g)=mk g g from projMk _ g,mk_self,zero_mul,
        show q (mk _ b)=mk g b from projMk _ b] at h
      exact mk_eq_zero.mp h
  have nil : IsNilpotent N := ⟨e,by rw [kerEq,Ideal.span_singleton_pow,← map_pow,mk_self]; simp⟩
  let eqv := Ideal.quotientKerAlgEquivOfSurjective qs
  let finiteTraceL := (powerBasis hg.ne_zero).finite
  let etaleTraceResidue : Algebra.FormallyEtale k L := Algebra.FormallyEtale.of_isSeparable _ _
  obtain ⟨s,hs⟩ := Algebra.FormallySmooth.exists_lift N nil eqv.symm.toAlgHom
  have sec (z : L) : q (s z)=z := by
    have eq := congrArg (fun f : L →ₐ[k] B ⧸ N ↦ eqv (f z)) hs
    change eqv (Ideal.Quotient.mk N (s z))=eqv (eqv.symm z) at eq
    rw [eqv.apply_symm_apply] at eq
    exact (Ideal.quotientKerAlgEquivOfSurjective_mk qs (s z)).symm.trans eq
  let traceResidueAlgebra := s.toAlgebra
  let traceResidueTower : IsScalarTower k L B :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (s.commutes c).symm
  let traceFiniteB := (powerBasis (pow_ne_zero e hg.ne_zero)).finite
  let traceFiniteBL : Module.Finite L B := Module.Finite.of_restrictScalars_finite k L B
  have rankL : Module.finrank L B=e := by
    have H := Module.finrank_mul_finrank k L B
    rw [show Module.finrank k L=g.natDegree from rk hg.ne_zero,
      show Module.finrank k B=(g^e).natDegree from rk (pow_ne_zero _ hg.ne_zero),
      natDegree_pow] at H
    exact Nat.eq_of_mul_eq_mul_left hg.natDegree_pos (H.trans (Nat.mul_comm ..))
  have tr (z : B) : trace k B z=e*trace k L (q z) := by
    have diff : z-s (q z)∈N := by change q (_-_)=0; rw [map_sub,sec,sub_self]
    have nd : IsNilpotent (z-s (q z)) := by
      obtain ⟨i,hi⟩ := nil; refine ⟨i,?_⟩
      have m := Ideal.pow_mem_pow diff i; rwa [hi,Ideal.zero_eq_bot,Ideal.mem_bot] at m
    have zero := (Algebra.isNilpotent_trace_of_isNilpotent (R := k) nd).eq_zero
    rw [map_sub,sub_eq_zero] at zero; rw [zero,← trace_trace (R := k) (S := L)]
    change trace k L (trace L B (algebraMap L B (q z)))=_
    rw [trace_algebraMap,rankL]; change (trace k L) (e • q z) = _; rw [map_nsmul,nsmul_eq_mul]
  change (∀ y : B, trace k B (mk _ x*y)=0) ↔ _
  have hx : q (mk (g^e) x)=mk g x := projMk _ x
  simp_rw [tr,map_mul,hx]; by_cases z : (e:k)=0
  · simp [z]
  · simp only [z,false_or,mul_eq_zero]; rw [← mk_eq_zero (f := g)]
    constructor
    · intro h; apply (traceForm_nondegenerate k L).1; intro y; obtain ⟨b,rfl⟩ := qs y; exact h b
    · intro h y; simp [h]

private def crt {f g : k[X]} (h : IsCoprime f g) : A (f * g) ≃ₐ[k] A f × A g := by
  let F := (proj (dvd_mul_right f g)).prod (proj (dvd_mul_left g f))
  have key (b : k[X]) : F (mk (f*g) b)=(mk f b,mk g b) := Prod.ext (projMk _ _) (projMk _ _)
  apply AlgEquiv.ofBijective F; constructor
  · apply (injective_iff_map_eq_zero _).mpr; intro z; obtain ⟨b,rfl⟩ := mk_surjective z
    rw [key]; intro q
    exact mk_eq_zero.mpr (h.mul_dvd (mk_eq_zero.mp (congrArg Prod.fst q))
      (mk_eq_zero.mp (congrArg Prod.snd q)))
  · rintro ⟨a,b⟩; obtain ⟨u,rfl⟩ := mk_surjective a; obtain ⟨v,rfl⟩ := mk_surjective b
    obtain ⟨c,d,e⟩ := h; refine ⟨mk _ (u*(d*g)+v*(c*f)),?_⟩; rw [key]; apply Prod.ext
    · change mk f _=mk f u; rw [show d*g=1-c*f by linear_combination e]; simp [map_mul,mk_self]
    · change mk g _=mk g v; rw [show c*f=1-d*g by linear_combination e]; simp [map_mul,mk_self]
private lemma splitKill {f g : k[X]} (hf : f ≠ 0) (hg : g ≠ 0) (h : IsCoprime f g) (x : k[X]) :
    kill (f * g) x ↔ kill f x ∧ kill g x := by
  let finiteTraceLeft := (powerBasis hf).finite; let finiteTraceRight := (powerBasis hg).finite
  let E := crt h
  have val : E (mk (f*g) x)=(mk f x,mk g x) := Prod.ext (projMk _ _) (projMk _ _)
  have te (z : A (f*g)) : trace k _ (mk _ x*z) =
      trace k (A f) (mk _ x*(E z).1)+trace k (A g) (mk _ x*(E z).2) := by
    rw [← trace_eq_of_algEquiv E,map_mul,val,trace_prod_apply]; rfl
  unfold kill; simp_rw [te]; constructor
  · intro v; exact ⟨fun y ↦ by simpa using v (E.symm (y,0)),fun y ↦ by simpa using v (E.symm (0,y))⟩
  · rintro ⟨l,r⟩ y; rw [l,r,zero_add]

private def live [DecidableEq k] (U : Finset k[X]) (e : k[X] → ℕ) : k[X] :=
  ∏ g ∈ U, if (e g:k)=0 then 1 else g
private lemma factors [DecidableEq k] [PerfectField k] (U : Finset k[X]) (e : k[X] → ℕ)
    (H : ∀ g ∈ U, g.Monic ∧ Irreducible g ∧ 0 < e g) (x : k[X]) :
    kill (∏ g ∈ U,g ^ e g) x ↔ live U e ∣ x := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    rw [live,Finset.prod_empty,Finset.prod_empty]; refine ⟨fun _ ↦ one_dvd _,?_⟩
    intro _ y; have eq : mk (1:k[X]) x=0 := mk_eq_zero.mpr (one_dvd x)
    change trace k _ (_*y)=0; rw [eq,zero_mul]; exact LinearMap.map_zero _
  | @insert g U hn ih =>
    have G := H g (by simp); have HU (f) (hf : f∈U) := H f (Finset.mem_insert_of_mem hf)
    have co (f) (hf : f∈U) : IsCoprime g f := by
      apply G.2.1.prime.coprime_iff_not_dvd.mpr; intro d
      have as := G.2.1.associated_of_dvd (HU f hf).2.1 d
      exact hn ((eq_of_monic_of_associated G.1 (HU f hf).1 as).symm ▸ hf)
    have powco : IsCoprime (g^e g) (∏ f∈U,f^e f) := IsCoprime.prod_right (fun f hf ↦ (co f hf).pow)
    have lc : IsCoprime g (live U e) := by
      unfold live; apply IsCoprime.prod_right; intro f hf
      split_ifs <;> first | exact isCoprime_one_right | exact co f hf
    rw [Finset.prod_insert hn,splitKill (pow_ne_zero _ G.2.1.ne_zero)
      (Finset.prod_ne_zero_iff.mpr fun f hf ↦ pow_ne_zero _ (HU f hf).2.1.ne_zero) powco,
      primary G.2.1 (e g) G.2.2.ne',ih HU]; simp only [live,Finset.prod_insert hn]; split_ifs with h
    · simp [h]
    · simp only [h,false_or]; exact ⟨fun z ↦ lc.mul_dvd z.1 z.2,
        fun z ↦ ⟨(dvd_mul_right ..).trans z,(dvd_mul_left ..).trans z⟩⟩

/-- **The trace radical of a polynomial fiber detects multiplicities in the ground field.**
Let $k$ be a finite field and $f=\prod g_i^{e_i}\in k[x]$ with distinct monic irreducible $g_i$. The
radical of the trace pairing on $k[x]/(f)$ is generated by $\prod g_i$ over the $i$ with $e_i\ne0$
in $k$, and the quotient has dimension $\sum\deg g_i$ over those $i$.

Source: A. V. Sutherland, MIT 18.785, Fall 2016, Lecture 12, Lemma 12.18, pp. 6–7,
<https://math.mit.edu/classes/18.785/2016fa/LectureNotes12.pdf#page=6>, gives the criterion
for a nondegenerate trace form. The exact radical and rank are derived here. -/
public theorem finite_polynomial_fiber_trace_radical (k : Type*) [Field k] [Finite k]
    [DecidableEq k] (U : Finset k[X]) (e : k[X] → ℕ)
    (H : ∀ g ∈ U, g.Monic ∧ Irreducible g ∧ 0 < e g) :
    let F := ∏ g ∈ U,g ^ e g; let G := ∏ g ∈ U,if (e g : k) = 0 then 1 else g
    (∀ z : AdjoinRoot F, (∀ y, Algebra.trace k (AdjoinRoot F) (z * y) = 0) ↔
      z ∈ Ideal.span {mk F G}) ∧
      Module.finrank k (LinearMap.range (traceForm k (AdjoinRoot F))) =
        ∑ g ∈ U,if (e g : k) = 0 then 0 else g.natDegree := by
  intro F G
  have nz : F≠0 := Finset.prod_ne_zero_iff.mpr fun g hg ↦ pow_ne_zero _ (H g hg).2.1.ne_zero
  have mg : G.Monic := by
    apply monic_prod_of_monic; intro g hg; split_ifs <;> first | exact monic_one | exact (H g hg).1
  have dv : G∣F := by
    apply Finset.prod_dvd_prod_of_dvd; intro g hg
    split_ifs <;> first | exact one_dvd _ | exact dvd_pow_self _ (H g hg).2.2.ne'
  let q := proj dv
  have cond (z : A F) : (∀ y, trace k _ (z*y)=0) ↔ q z=0 := by
    obtain ⟨b,rfl⟩ := mk_surjective z; rw [projMk,mk_eq_zero]; exact factors U e H b
  have img (z : A F) : q z=0 ↔ z∈Ideal.span {mk F G} := by
    obtain ⟨b,rfl⟩ := mk_surjective z; rw [projMk,mk_eq_zero]; constructor
    · rintro ⟨c,rfl⟩; exact Ideal.mem_span_singleton.mpr ⟨_,map_mul ..⟩
    · rintro h; obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp h; have t := congrArg q hu
      rw [map_mul,show q (mk F G)=mk G G from projMk dv G,mk_self,zero_mul,
        show q (mk F b)=mk G b from projMk dv b] at t; exact mk_eq_zero.mp t
  refine ⟨fun z ↦ (cond z).trans (img z),?_⟩
  let finiteTraceSource := (powerBasis nz).finite
  have ker : LinearMap.ker (traceForm k (A F)) = LinearMap.ker q.toLinearMap := by
    ext x; change traceForm k (A F) x=0 ↔ q x=0; rw [← cond]; exact LinearMap.ext_iff
  have a := (traceForm k (A F)).finrank_range_add_finrank_ker
  have b := q.toLinearMap.finrank_range_add_finrank_ker
  rw [ker] at a; rw [LinearMap.range_eq_top.mpr (projSurj dv),finrank_top,rk mg.ne_zero] at b
  have dg : G.natDegree = ∑ g∈U,if (e g:k)=0 then 0 else g.natDegree := by
    change (live U e).natDegree = _; unfold live
    rw [natDegree_prod]; swap
    · intro i hi; split_ifs <;> first | exact one_ne_zero | exact (H i hi).2.1.ne_zero
    · apply Finset.sum_congr rfl; intro g hg; split_ifs <;> simp
  rw [← dg]; exact Nat.add_right_cancel (a.trans b.symm)

private lemma rankLinear (k : Type*) [Field k] [Finite k] [DecidableEq k] (u : k)
    (e : ℕ) (he : 0 < e) :
    Module.finrank k (LinearMap.range (traceForm k (A ((X - C u) ^ e)))) =
      if (e : k) = 0 then 0 else 1 := by
  let g := X-C u
  have H := (finite_polynomial_fiber_trace_radical k {g} (fun _ ↦ e) (by
    intro f hf; simp only [Finset.mem_singleton] at hf; subst f
    exact ⟨monic_X_sub_C _,irreducible_X_sub_C _,he⟩)).2
  have eq : (∏ f ∈ ({g} : Finset k[X]), f^e)=g^e := Finset.prod_singleton ..
  let rank (f : k[X]) := Module.finrank k (LinearMap.range (traceForm k (A f)))
  change rank _ = _ at H
  exact (congrArg rank eq).symm.trans (H.trans (by simp [g]))

public instance traceFiberPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- **Two ramified polynomial fibers have trace ranks zero and one.**
On $\mathbb F_2[x]/(x^2+1)$ the trace pairing is identically zero. On $\mathbb
F_5[x]/(x^4+x^3+x^2+x+1)=\mathbb F_5[x]/((x-1)^4)$ it has a three-dimensional radical and a
one-dimensional nondegenerate quotient.

Source: A. V. Sutherland, MIT 18.785, Fall 2021, Lecture 5, Example 5.34, p. 10,
<https://math.mit.edu/classes/18.785/2021fa/LectureNotes5.pdf#page=10>, and Fall 2016,
Lecture 6, Example 6.14, p. 8,
<https://math.mit.edu/classes/18.785/2016fa/LectureNotes6.pdf#page=8>.
The two polynomial fibers are stated; the ranks are derived here. -/
public theorem gaussian_and_fifth_cyclotomic_trace_ranks :
    (∀ x y : AdjoinRoot (X ^ 2 + 1 : (ZMod 2)[X]), trace (ZMod 2) _ (x * y) = 0) ∧
    let R := AdjoinRoot (cyclotomic 5 (ZMod 5))
    Module.finrank (ZMod 5) (LinearMap.range (traceForm (ZMod 5) R)) = 1 ∧
    Module.finrank (ZMod 5) (LinearMap.ker (traceForm (ZMod 5) R)) = 3 := by
  constructor
  · have eq : (X^2+1 : (ZMod 2)[X])=(X-C 1)^2 := by
      rw [C_1,sub_sq,show (2:(ZMod 2)[X])=0 by exact CharP.cast_eq_zero _ 2]; ring
    rw [eq]; intro x y; obtain ⟨b,rfl⟩ := mk_surjective x
    exact (primary (irreducible_X_sub_C (1:ZMod 2)) 2 (by decide) b).mpr (Or.inl (by decide)) y
  · have fe : cyclotomic 5 (ZMod 5)=(X-C 1)^4 := by
      have := cyclotomic_prime (R := ZMod 5) (p := 5)
      rw [this,C_1]; norm_num [Finset.sum_range_succ]; ring_nf
      have five : (5:(ZMod 5)[X])=0 := CharP.cast_eq_zero _ 5
      linear_combination (X-X^2+X^3)*five
    dsimp only; rw [fe]; have rk1 := rankLinear (ZMod 5) 1 4 (by decide)
    rw [ite_eq_right (by decide : ((4:ℕ):ZMod 5)≠0)] at rk1; refine ⟨rk1,?_⟩
    let finiteFifthTraceFiber := ((monic_X_sub_C (1:ZMod 5)).pow 4).finite_adjoinRoot
    have a := (traceForm (ZMod 5) (A ((X-C (1:ZMod 5))^4))).finrank_range_add_finrank_ker
    have dim : Module.finrank (ZMod 5) (A ((X-C (1:ZMod 5))^4))=4 := by
      rw [rk (pow_ne_zero _ (X_sub_C_ne_zero (1:ZMod 5))),natDegree_pow,natDegree_X_sub_C]
    rw [rk1,dim] at a
    change Module.finrank (ZMod 5) (LinearMap.ker (traceForm (ZMod 5) (A ((X-C (1:ZMod 5))^4))))=3
    omega

end
end MetaMathlibExt
