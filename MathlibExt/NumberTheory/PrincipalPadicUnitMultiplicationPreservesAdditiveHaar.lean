/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.Ring

/-! # Restricted additive Haar measure on the principal units of the p-adics -/

namespace MetaMathlibExt
open MeasureTheory MeasureTheory.Measure Set Metric TopologicalSpace

/-- **Multiplication by a principal $p$-adic unit preserves restricted additive Haar measure.**
Let $U_1=1+p\mathbb Z_p$, the open ball of radius one about one in $\mathbb Q_p$. For any
additive Haar measure $\mu$ and $u\in U_1$, multiplication by $u$ preserves $\mu|_{U_1}$.
Consequently $\mu(uE)=\mu(E)$ for every measurable subset $E$ of $U_1$.

Source: W. Stein, [*Algebraic Number Theory, a Computational Approach*](https://wstein.org/books/ant/ant.pdf),
§15.1, Lemma 15.1.15, p. 162, specialized to $\mathbb Q_p$. -/
public theorem principal_padic_unit_multiplication_preserves_additive_haar (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] (μ : Measure ℚ_[p]) [μ.IsAddHaarMeasure]
    (u : ℚ_[p]) (hu : ‖u - 1‖ < 1) :
    let U := {x : ℚ_[p] | ‖x - 1‖ < 1}
    MeasurePreserving (fun x : ℚ_[p] ↦ u * x) (μ.restrict U) (μ.restrict U) ∧
      ∀ E : Set ℚ_[p], MeasurableSet E → E ⊆ U → μ ((fun x : ℚ_[p] ↦ u * x) '' E) = μ E := by
  have N : ‖u‖=1 := by
    have A := Padic.nonarchimedean (u-1) 1
    have B := Padic.nonarchimedean u (-(u-1))
    rw [sub_add_cancel,norm_one,max_eq_right hu.le] at A
    rw [show u+ -(u-1)=1 by ring,norm_one,norm_neg,le_max_iff] at B
    exact le_antisymm A (B.resolve_right hu.not_ge)
  have nz : u≠0 := by intro H; rw [H,norm_zero] at N; exact zero_ne_one N
  let f := Homeomorph.mulLeft₀ u nz
  have cont : Continuous (fun x : ℚ_[p] ↦ u*x) := continuous_const.mul continuous_id
  let O : PositiveCompacts ℚ_[p] := ⟨⟨closedBall 0 1,isCompact_closedBall ..⟩,
    ⟨0,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ zero_lt_one)⟩⟩
  have preO : (fun x : ℚ_[p] ↦ u*x) ⁻¹' (O : Set ℚ_[p]) = O := by
    ext x; change dist (u*x) 0≤1 ↔ dist x 0≤1; simp [dist_zero_right,norm_mul,N]
  let m := AddMonoidHom.mulLeft u
  let : (μ.map (fun x : ℚ_[p] ↦ u*x)).IsAddHaarMeasure :=
    isAddHaarMeasure_map μ m cont f.surjective f.isClosedEmbedding.tendsto_cocompact
  have mp : MeasurePreserving (fun x : ℚ_[p] ↦ u*x) μ μ := by
    refine ⟨cont.measurable,?_⟩
    calc μ.map _ = (μ.map (fun x : ℚ_[p] ↦ u*x)) O • addHaarMeasure O := addHaarMeasure_unique _ O
         _ = μ O • addHaarMeasure O := by
           rw [map_apply cont.measurable O.isCompact.measurableSet,preO]
         _ = μ := (addHaarMeasure_unique μ O).symm
  let U := {x : ℚ_[p] | ‖x-1‖<1}
  have sub (x : ℚ_[p]) : u*x-1=u*(x-1)+(u-1) := by ring
  have pre : (fun x : ℚ_[p] ↦ u*x) ⁻¹' U=U := by
    ext x; change ‖u*x-1‖<1 ↔ ‖x-1‖<1
    constructor
    · intro H
      have A := Padic.nonarchimedean (u*x-1) (-(u-1))
      rw [show u*x-1+ -(u-1)=u*(x-1) by ring,norm_mul,N,one_mul,norm_neg] at A
      exact A.trans_lt (max_lt H hu)
    · intro H; rw [sub]; apply (Padic.nonarchimedean ..).trans_lt
      rw [norm_mul,N,one_mul]; exact max_lt H hu
  have UM : MeasurableSet U := (isOpen_lt (continuous_id.sub continuous_const).norm
    continuous_const).measurableSet
  have restricted := mp.restrict_preimage UM; rw [pre] at restricted
  refine ⟨restricted,?_⟩
  intro E hE _
  have M := mp.measure_preimage ((f.toMeasurableEquiv.measurableSet_image.mpr hE).nullMeasurableSet)
  change μ (f ⁻¹' (f '' E)) = μ (f '' E) at M
  rw [f.injective.preimage_image] at M; exact M.symm

end MetaMathlibExt
