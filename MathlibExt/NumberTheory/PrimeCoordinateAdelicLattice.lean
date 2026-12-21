/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import MathlibExt.NumberTheory.Rat.LocalGlobal
import Mathlib.Tactic

namespace MetaMathlibExt
open Filter Set Ideal Topology
open scoped RestrictedProduct TensorProduct Topology

public instance primeCoordinatePrime (v : Nat.Primes) : Fact v.val.Prime := ⟨v.2⟩
local notation "𝒫" => Nat.Primes
/-- Rational finite adeles in elementary prime coordinates. -/
public abbrev PrimeCoordinateAdeles := Πʳ v : 𝒫, [ℚ_[v.val], PadicInt.subring v.val]
local notation "𝔄" => PrimeCoordinateAdeles
/-- The product of the rational local integer rings. -/
public abbrev conradIntegralProduct := (v : 𝒫) → ℤ_[v.val]
/-- The product of their residue fields. -/
public abbrev conradResidueProduct := (v : 𝒫) → ZMod v.val

local notation "𝒵" => conradIntegralProduct
local notation "𝓡" => conradResidueProduct

private lemma opened (v : 𝒫) : IsOpen ((PadicInt.subring v.val : Set ℚ_[v.val])) := by
  convert IsUltrametricDist.isOpen_closedBall (x:=(0:ℚ_[v.val])) (r:=(1:ℝ)) (by norm_num) using 1
  ext x; simp [Metric.mem_closedBall,PadicInt.mem_subring_iff]
private instance primeCoordinateOpen :
    Fact (∀ v : 𝒫, IsOpen (PadicInt.subring v.val : Set ℚ_[v.val])) := ⟨opened⟩

/-- The diagonal inclusion of the product of the local integer rings. -/
public def primeCoordinateIntegral : 𝒵 →+* 𝔄 where
  toFun x := ⟨fun v ↦ x v,Eventually.of_forall fun v ↦ (x v).2⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- The adele whose component at $p$ equals $p$. -/
public noncomputable def primeCoordinateElement : 𝔄 :=
  primeCoordinateIntegral (fun v ↦ (v.val : ℤ_[v.val]))

/-- The finite-support ideal of the product of the residue fields. -/
public def primeCoordinateFiniteSupport : Ideal 𝓡 where
  carrier := {x | ∀ᶠ v in cofinite, x v=0}
  zero_mem' := by change ∀ᶠ v : 𝒫 in cofinite, (0:ZMod v.val)=0; exact .of_forall fun _ ↦ rfl
  add_mem' := by
    intro a b ha hb
    change ∀ᶠ v in cofinite, a v=0 at ha; change ∀ᶠ v in cofinite, b v=0 at hb
    change ∀ᶠ v in cofinite, a v+b v=0
    filter_upwards [ha,hb] with i hi hj; rw [hi,hj,zero_add]
  smul_mem' := by
    intro a x hx; change ∀ᶠ v in cofinite, x v=0 at hx
    change ∀ᶠ v in cofinite, a v*x v=0
    filter_upwards [hx] with i hi; rw [hi,mul_zero]

noncomputable section
private abbrev α := primeCoordinateElement
private abbrev emb := primeCoordinateIntegral
private abbrev I := (span {α} : Ideal 𝔄)
private def red : 𝒵 →+* 𝓡 := RingHom.pi (fun v ↦ PadicInt.toZMod.comp (Pi.evalRingHom _ v))
private lemma integral_mod (x : 𝔄) : x∈I ↔
    ∀ᶠ v in cofinite, x v / (v.val : ℚ_[v.val]) ∈ PadicInt.subring v.val := by
  constructor
  · rw [Ideal.mem_span_singleton]; rintro ⟨y,rfl⟩
    filter_upwards [y.2] with v hv; change v.val*y v/(v.val : ℚ_[v.val]) ∈ PadicInt.subring v.val
    rwa [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr v.2.ne_zero)]
  · intro h; rw [Ideal.mem_span_singleton]; refine ⟨⟨_,h⟩,?_⟩; ext v
    change x v=v.val*(x v/(v.val : ℚ_[v.val])); field_simp [v.2.ne_zero]
private lemma integral_div (v : 𝒫) (t : ℤ_[v.val]) :
    (t:ℚ_[v.val])/v.val ∈ PadicInt.subring v.val ↔ PadicInt.toZMod t=0 := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]
  constructor
  · intro h; refine ⟨⟨_,h⟩,PadicInt.ext ?_⟩
    change (t:ℚ_[v.val])=v.val*(t/v.val : ℚ_[v.val]); field_simp [v.2.ne_zero]
  · rintro ⟨w,rfl⟩; change (v.val*(w:ℚ_[v.val]))/v.val ∈ _
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr v.2.ne_zero)]; exact w.2
private lemma compare (z : 𝒵) : emb z∈I ↔ red z∈primeCoordinateFiniteSupport := by
  rw [integral_mod]; change _ ↔ ∀ᶠ v in cofinite, PadicInt.toZMod (z v)=0
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun v ↦ integral_div v (z v))

private def project := (Ideal.Quotient.mk I).comp emb
private def residues := (Ideal.Quotient.mk primeCoordinateFiniteSupport).comp red
private lemma project_onto : Function.Surjective project := by
  classical
  intro x; obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective x
  let z (v : 𝒫) : ℤ_[v.val] := if h : t v ∈ PadicInt.subring v.val then ⟨_,h⟩ else 0
  refine ⟨z,Ideal.Quotient.eq.mpr ((integral_mod _).mpr ?_)⟩
  filter_upwards [t.2] with v hv; change (((z v:ℤ_[v.val]):ℚ_[v.val])-t v)/v.val ∈ _
  change t v ∈ PadicInt.subring v.val at hv
  rw [show z v=⟨t v,hv⟩ from dite_eq_left hv]; simp
private lemma residues_onto : Function.Surjective residues := by
  intro x; obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨fun v ↦ ((t v).val:ℤ_[v.val]),?_⟩; apply congrArg (Ideal.Quotient.mk _); ext v
  change PadicInt.toZMod ((t v).val:ℤ_[v.val])=t v; rw [map_natCast,ZMod.natCast_zmod_val]
private lemma quotient_equiv : Nonempty ((𝔄 ⧸ I) ≃+* (𝓡 ⧸ primeCoordinateFiniteSupport)) := by
  have eq : RingHom.ker project=RingHom.ker residues := by
    ext x; change Ideal.Quotient.mk I (emb x)=0 ↔ Ideal.Quotient.mk _ (red x)=0
    rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.Quotient.eq_zero_iff_mem]; exact compare _
  let E := (RingHom.quotientKerEquivOfSurjective project_onto).symm.trans (Ideal.quotEquivOfEq eq)
  exact ⟨E.trans
    (RingHom.quotientKerEquivOfSurjective residues_onto)⟩

private lemma emb_cont : Continuous emb := by
  exact (RestrictedProduct.isEmbedding_structureMap (R:=fun v : 𝒫 ↦ ℚ_[v.val])
    (A:=fun v ↦ (PadicInt.subring v.val : Set ℚ_[v.val])) (𝓕:=cofinite)).continuous

private lemma ideal_dense : Dense (I : Set 𝔄) := by
  classical
  let J := I.toAddSubgroup.topologicalClosure
  have integral_mem (z : 𝒵) : emb z ∈ J := by
    let f (s : Finset 𝒫) (v : 𝒫) : ℤ_[v.val] := if v ∈ s then z v else 0
    have lim : Tendsto f atTop (𝓝 z) := tendsto_pi_nhds.mpr fun v ↦
      tendsto_atTop_of_eventually_const (i₀:={v})
        (fun s hs ↦ ite_eq_left (Finset.singleton_subset_iff.mp hs.le))
    apply mem_closure_of_tendsto (emb_cont.continuousAt.tendsto.comp lim)
    apply Eventually.of_forall; intro s; apply (compare _).2
    change ∀ᶠ v in cofinite, PadicInt.toZMod (f s v)=0
    filter_upwards [s.finite_toSet.compl_mem_cofinite] with v hv; simp [f,show v∉s from hv]
  intro x; obtain ⟨z,hz⟩ := project_onto (Ideal.Quotient.mk I x)
  have diff : emb z-x ∈ I := Ideal.Quotient.eq.mp hz
  change x ∈ J; simpa using J.sub_mem (integral_mem z) (I.toAddSubgroup.le_topologicalClosure diff)

private lemma proper : (1:𝔄)∉I := by
  intro h; have hh := (compare (1:𝒵)).1 (by simpa using h)
  change ∀ᶠ v : 𝒫 in cofinite, PadicInt.toZMod (1:ℤ_[v.val])=0 at hh
  obtain ⟨v,hv⟩ := hh.exists; exact one_ne_zero ((map_one _).symm.trans hv)

/-- **The module generated by the prime-coordinate adele is free but is not a full lattice.**
Let $\alpha$ be the finite adele of $\mathbb Q$ with component $p$ at every prime $p$, and
$L=\widehat{\mathbb Z}\alpha$, where $\widehat{\mathbb Z}=\prod_p\mathbb Z_p$. Then $L$ is free of
rank one and compact but not open. Extending scalars maps onto a dense proper principal ideal
($\alpha$) rather than the whole adele ring. Modulo this ideal, reduction at almost every prime
gives a product of residue fields modulo its finite-support ideal. The original compact module meets
the rational diagonal only at zero.

Source: Brian Conrad, *K-structures*, Math 248B, Example 2.1, p. 2,
<https://math.stanford.edu/~conrad/248BPage/handouts/Kstructure.pdf#page=2>. The element
with coordinate $p$ at every prime, the density, the quotient and the trivial intersection with the
rational diagonal are derived here. -/
public theorem prime_coordinate_adelic_lattice :
    let α := primeCoordinateElement
    let e := primeCoordinateIntegral
    letI _coeff : Algebra 𝒵 𝔄 := e.toAlgebra
    ∃ (L : Submodule 𝒵 𝔄) (basis : 𝒵 ≃ₗ[𝒵] L)
      (extn : 𝔄 ⊗[𝒵] L →ₗ[𝒵] 𝔄),
      (∀ z, (basis z : 𝔄)=α*e z) ∧ (∀ a z, extn (a ⊗ₜ z)=a*(z:𝔄)) ∧
      Function.Injective extn ∧ Set.range extn=((span {α} : Ideal 𝔄) : Set 𝔄) ∧
      IsCompact (L : Set 𝔄) ∧ ¬IsOpen (L : Set 𝔄) ∧ Dense ((span {α} : Ideal 𝔄) : Set 𝔄) ∧
      (1:𝔄)∉(span {α} : Ideal 𝔄) ∧
      Nonempty ((𝔄 ⧸ span {α}) ≃+* (𝓡 ⧸ primeCoordinateFiniteSupport)) ∧
      ∀ q : ℚ, ∀ x : 𝔄, x ∈ L → (∀ v : 𝒫, x v=(q:ℚ_[v.val])) → q=0 := by
  classical
  intro a e
  let coeff : Algebra 𝒵 𝔄 := e.toAlgebra
  have cancel : Function.Injective (fun x : 𝔄 ↦ a*x) := by
    intro x y eq; ext v
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr v.2.ne_zero : (v.val:ℚ_[v.val])≠0)
      (congrArg (fun z : 𝔄 ↦ z v) eq)
  let inc : 𝒵 →ₗ[𝒵] 𝔄 :=
    { toFun z := a*e z, map_add' x y := by rw [map_add,mul_add]
      map_smul' r z := by change a*e (r*z)=e r*(a*e z); rw [map_mul]; ring }
  have inj : Function.Injective inc := by
    intro x y eq; funext v; exact PadicInt.ext (congrArg (fun t : 𝔄 ↦ t v) (cancel eq))
  let b := LinearEquiv.ofInjective inc inj
  let eqv := (TensorProduct.congr (LinearEquiv.refl 𝒵 𝔄) b.symm).trans
    (TensorProduct.rid 𝒵 𝔄)
  let f := ((LinearMap.mul 𝒵 𝔄 a).comp eqv.toLinearMap)
  have member : (inc.range : Set 𝔄) ⊆ (I : Set 𝔄) := by
    rintro _ ⟨z,rfl⟩; exact Ideal.mem_span_singleton.mpr ⟨e z,rfl⟩
  refine ⟨inc.range,b,f, fun _ ↦ rfl, ?_, cancel.comp eqv.injective, ?_, ?_, ?_,
    ideal_dense, proper,quotient_equiv,?_⟩
  · intro x z; obtain ⟨t,rfl⟩ := b.surjective z
    change a*eqv (x ⊗ₜ b t)=x*inc t
    simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      LinearEquiv.symm_apply_apply, TensorProduct.rid_tmul, Algebra.smul_def, LinearMap.coe_mk,
      AddHom.coe_mk, inc, e, eqv, coeff]
    change a*(e t*x)=x*(a*e t); ring
  · ext x; rw [SetLike.mem_coe,Ideal.mem_span_singleton]; change (∃ y, a*eqv y=x) ↔ a ∣ x
    constructor
    · rintro ⟨y,rfl⟩; exact ⟨_,rfl⟩
    · rintro ⟨y,rfl⟩; exact ⟨eqv.symm y,by rw [eqv.apply_symm_apply]⟩
  · exact isCompact_range ((continuous_const.mul emb_cont) : Continuous (fun z ↦ a*e z))
  · intro op; have oi := I.toAddSubgroup.isOpen_of_mem_nhds (Filter.mem_of_superset
      (op.mem_nhds inc.range.zero_mem) member)
    have t := ideal_dense (1:𝔄); change (1:𝔄) ∈ closure (I.toAddSubgroup : Set 𝔄) at t
    rw [(I.toAddSubgroup.isClosed_of_isOpen oi).closure_eq] at t; exact proper t
  · rintro q _ ⟨z,rfl⟩ hq; by_contra hn
    obtain ⟨l,hl,hprime⟩ := Nat.exists_infinite_primes (q.num.natAbs*q.den+1)
    let v : 𝒫 := ⟨l,hprime⟩
    have primeHere : Fact v.val.Prime := ⟨v.2⟩
    have nd : ¬l ∣ q.num.natAbs*q.den := by
      apply Nat.not_dvd_of_pos_of_lt _ (by omega)
      exact Nat.mul_pos (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hn)) q.den_pos
    have norm := Padic.norm_ratCast_eq_one_of_not_dvd (p:=v.val) (q:=q) nd
    have val := hq v; change (v.val:ℚ_[v.val])*(z v)=(q:ℚ_[v.val]) at val
    rw [←val,norm_mul,Padic.norm_p] at norm
    have lt : (v.val:ℝ)⁻¹<1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast v.2.one_lt)
    have bound := mul_le_mul_of_nonneg_left (z v).2
      (inv_nonneg.mpr (Nat.cast_nonneg v.val : (0:ℝ)≤v.val))
    rw [mul_one,norm] at bound; exact lt.not_ge bound

end
end MetaMathlibExt
