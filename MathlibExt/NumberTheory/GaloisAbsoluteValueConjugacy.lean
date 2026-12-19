/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.AbsoluteValue.Equivalence
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Topology.Sequences
import Mathlib.Tactic

/-!
# Conjugacy of extensions of an absolute value

## References

* Keith Conrad, *Equivalence of absolute values*, Theorem 3.4.
-/

namespace AbsoluteValue
open Filter
open scoped Topology

private def twist {F E : Type*} [Field F] [Field E] [Algebra F E]
    (v : AbsoluteValue E ℝ) (σ : E ≃ₐ[F] E) : AbsoluteValue E ℝ where
  toFun x := v (σ x)
  map_mul' x y := by rw [map_mul,map_mul]
  eq_zero' x := v.eq_zero.trans (map_eq_zero_iff σ σ.injective)
  nonneg' _ := v.nonneg _
  add_le' _ _ := by rw [map_add]; exact v.add_le ..

private lemma norm_rigid {F E : Type*} [Field F] [Field E] [Algebra F E]
    {a : AbsoluteValue F ℝ} (hn : a.IsNontrivial) {u v : AbsoluteValue E ℝ}
    (hu : ∀ x, u (algebraMap F E x) = a x) (hv : ∀ x, v (algebraMap F E x) = a x)
    (he : u.IsEquiv v) : u = v := by
  obtain ⟨c,_,e⟩ := isEquiv_iff_exists_rpow_eq.mp he
  obtain ⟨b,hb,h1⟩ := hn
  have H := congrFun e (algebraMap F E b); change u _ ^ c=v _ at H
  rw [hu,hv] at H
  have one : c=1 := (Real.rpow_right_inj (a.pos hb) h1).mp (by rwa [Real.rpow_one])
  ext x; have H := congrFun e x
  change u x ^ c=v x at H; simpa only [one,Real.rpow_one] using H

/-- **The Galois group acts transitively on normalized extensions of an absolute value.**
Let `E/F` be a finite Galois extension, let `a` be a nontrivial absolute value on `F`
satisfying the ultrametric inequality `a (x + y) ≤ max (a x) (a y)`, and let `u`, `v` be
real absolute values on `E` that both restrict to `a` on `F`. Then two things hold: if `u`
and `v` are equivalent, they are equal; and there is an automorphism `σ` of `E` over `F`
with `v x = u (σ x)` for every `x` in `E`.

Source: Keith Conrad, [*Equivalence of absolute values*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/equivabsvalues.pdf), Theorem 3.4, pp. 5–6. The proof follows the source's comparison of the norm as a product of conjugates after weak approximation. Unlike the source, it also approximates the conjugates of the second extension, so it does not use the non-Archimedean hypothesis; that hypothesis is kept from the source. -/
public theorem galois_conjugacy_extended_absolute_values {F E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] [IsGalois F E] (a : AbsoluteValue F ℝ)
    (hn : a.IsNontrivial) (_hna : ∀ x y, a (x + y) ≤ max (a x) (a y))
    (u v : AbsoluteValue E ℝ) (hu : ∀ x, u (algebraMap F E x) = a x)
    (hv : ∀ x, v (algebraMap F E x) = a x) :
    (u.IsEquiv v → u=v) ∧ ∃ σ : E ≃ₐ[F] E, ∀ x, v x=u (σ x) := by
  classical
  refine ⟨norm_rigid hn hu hv,?_⟩
  let G := E ≃ₐ[F] E
  let V : Finset (AbsoluteValue E ℝ) := Finset.univ.image (twist (F := F) u) ∪
    Finset.univ.image (twist (F := F) v)
  have uc (σ : G) : twist u σ ∈ V :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨σ,by simp,rfl⟩)
  have vc (σ : G) : twist v σ ∈ V :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨σ,by simp,rfl⟩)
  let idG : G := AlgEquiv.refl
  have vi : twist v idG = v := AbsoluteValue.ext fun _ => rfl
  have base (i : ↥V) (x : F) : i.val (algebraMap F E x) = a x := by
    rcases Finset.mem_union.mp i.2 with e|e
    · obtain ⟨σ,_,h⟩ := Finset.mem_image.mp e
      rw [←h]; exact (congrArg u (σ.commutes x)).trans (hu x)
    · obtain ⟨σ,_,h⟩ := Finset.mem_image.mp e
      rw [←h]; exact (congrArg v (σ.commutes x)).trans (hv x)
  have nt (i : ↥V) : i.val.IsNontrivial := by
    obtain ⟨x,h,h'⟩ := hn; exact ⟨algebraMap F E x,(map_ne_zero _).mpr h,by rwa [base]⟩
  have ne : Pairwise fun i j : ↥V => ¬i.val.IsEquiv j.val := by
    intro i j diff e; exact diff (Subtype.ext (norm_rigid hn (base i) (base j) e))
  by_contra! h
  have notu (σ : G) : twist u σ ≠ v := by
    intro e; obtain ⟨x,hx⟩ := h σ; exact hx (congrFun (congrArg DFunLike.coe e.symm) x)
  let t (i : ↥V) : E := if i.val=v then 0 else 1
  let target (i : ↥V) := WithAbs.toAbs i.val (t i)
  obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.mp ((denseRange_algebraMap_pi nt ne) target)
  choose x hx using hs
  have lim (i : ↥V) : Tendsto (fun n => i.val (x n)) atTop (𝓝 (i.val (t i))) := by
    have H := (tendsto_pi_nhds.mp ht i).norm
    convert H using 1
    · funext n; rw [←hx n]; rfl
    · rw [show ‖target i‖ = i.val (t i) from WithAbs.norm_toAbs_eq ..]
  have prod (w : AbsoluteValue E ℝ) (z : E) :
      ∏ σ : G, twist w σ z = w (algebraMap F E (Algebra.norm F z)) := by
    rw [Algebra.norm_eq_prod_automorphisms,map_prod]; rfl
  have lu := tendsto_finsetProd Finset.univ (fun σ (_ : σ ∈ Finset.univ) => lim ⟨_,uc σ⟩)
  have lv := tendsto_finsetProd Finset.univ (fun σ (_ : σ ∈ Finset.univ) => lim ⟨_,vc σ⟩)
  have U : Tendsto (fun n => a (Algebra.norm F (x n))) atTop (𝓝 1) := by
    simpa only [prod,hu,t,notu,ite_false,map_one,Finset.prod_const_one] using lu
  have Z : ∏ σ : G, twist v σ (t ⟨_,vc σ⟩)=0 :=
    Finset.prod_eq_zero (Finset.mem_univ idG) (by simp [t,vi])
  have W : Tendsto (fun n => a (Algebra.norm F (x n))) atTop (𝓝 0) := by
    simpa only [prod,hv,Z] using lv
  exact one_ne_zero (tendsto_nhds_unique U W)

end AbsoluteValue
