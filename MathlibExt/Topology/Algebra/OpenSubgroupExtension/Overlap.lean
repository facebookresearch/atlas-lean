/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.OpenSubgroupExtension.Identity
import Mathlib.Tactic

/-!
# Marked partial conjugations between subgroup overlaps
-/

public noncomputable section
open Set Function Filter Topology
namespace Topology.OpenSubgroupExtension

variable {H G : Type*} [Group H] [Group G]

/-- **Overlap subgroup.** The elements $x\in H$ such that $g\,i(x)\,g^{-1}$ lies in the image of
$i$. -/
@[expose]
def overlap (i : H →* G) (g : G) : Subgroup H := i.range.comap ((MulAut.conj g).toMonoidHom.comp i)

lemma mem_overlap (i : H →* G) (g : G) (x : H) : x ∈ overlap i g ↔ ∃ y, i y = g*i x*g⁻¹ := Iff.rfl

private def lift (i : H →* G) (g : G) (x : overlap i g) : H := x.property.choose

private lemma lift_read (i : H →* G) (g : G) (x : overlap i g) :
    i (lift i g x) = g*i x.val*g⁻¹ := x.property.choose_spec

private def move (i : H →* G) (g : G) (x : overlap i g) : overlap i g⁻¹ :=
  ⟨lift i g x,x.val,by simp [lift_read,mul_assoc]⟩

/-- **Partial conjugation.** For injective $i$, the group isomorphism from `overlap i g` to
`overlap i g⁻¹` sending $x$ to the element $y$ with $i(y)=g\,i(x)\,g^{-1}$. -/
def partialConj (i : H →* G) (inj : Injective i) (g : G) : overlap i g ≃* overlap i g⁻¹ where
  toFun := move i g
  invFun y := ⟨lift i g⁻¹ y,y.val,by simp [lift_read,mul_assoc]⟩
  left_inv x := by apply Subtype.ext; apply inj; simp [move,lift_read,mul_assoc]
  right_inv y := by apply Subtype.ext; apply inj; simp [move,lift_read,mul_assoc]
  map_mul' x y := by apply Subtype.ext; apply inj; simp [move,lift_read,mul_assoc]

lemma partial_read (i : H →* G) (inj : Injective i) (g : G) (x : overlap i g) :
    i (partialConj i inj g x).val = g*i x.val*g⁻¹ := lift_read ..

lemma partial_inv_read (i : H →* G) (inj : Injective i) (g : G) (y : overlap i g⁻¹) :
    i ((partialConj i inj g).symm y).val = g⁻¹*i y.val*g := by
  change i (lift i g⁻¹ y) = _; simpa using lift_read i g⁻¹ y

variable [t : TopologicalSpace H] [IsTopologicalGroup H]

omit [IsTopologicalGroup H] in
private lemma necessary (i : H →* G) (inj : Injective i) (T : GroupTopology G) (e : Extends i T)
    (g : G) : IsOpen (overlap i g : Set H) ∧ Continuous (partialConj i inj g) ∧
      Continuous (partialConj i inj g).symm := by
  let _ := T.toTopologicalSpace; have : IsTopologicalGroup G := T.toIsTopologicalGroup
  have emb : IsOpenEmbedding i := e
  have c : Continuous (fun x : H => g*i x*g⁻¹) :=
    (continuous_const.mul emb.continuous).mul continuous_const
  refine ⟨emb.isOpen_range.preimage c,?_,?_⟩
  · apply IsInducing.subtypeVal.continuous_iff.mpr
    apply emb.isInducing.continuous_iff.mpr
    change Continuous (fun x : overlap i g => i (partialConj i inj g x).val)
    simp_rw [partial_read]; exact c.comp continuous_subtype_val
  · apply IsInducing.subtypeVal.continuous_iff.mpr
    apply emb.isInducing.continuous_iff.mpr
    change Continuous (fun y : overlap i g⁻¹ => i ((partialConj i inj g).symm y).val)
    simp_rw [partial_inv_read]
    exact (continuous_const.mul (emb.continuous.comp continuous_subtype_val)).mul continuous_const

omit [IsTopologicalGroup H] in
private lemma sufficient (i : H →* G) (inj : Injective i)
    (h : ∀ g, IsOpen (overlap i g : Set H) ∧ Continuous (partialConj i inj g)) : Compatible i := by
  intro g; rw [tendsto_map'_iff]
  have op := (h g).1.isOpenEmbedding_subtypeVal
  have src : map (Subtype.val : overlap i g → H) (𝓝 1) = 𝓝 1 := op.map_nhds_eq 1
  nth_rw 1 [← src]
  rw [tendsto_map'_iff]
  have m : Tendsto (fun x : overlap i g => (partialConj i inj g x).val) (𝓝 1) (𝓝 1) := by
    simpa [ContinuousAt,Function.comp_def] using
      (continuous_subtype_val.comp (h g).2).continuousAt (x := 1)
  have k := (tendsto_map (f := (i : H → G))).comp m
  change Tendsto (fun x : overlap i g => g*i x.val*g⁻¹) _ _
  simpa only [Function.comp_def,partial_read] using k

/-- **Partial conjugations characterize when a subgroup topology extends as an open subgroup.**
Let an abstract group contain a subgroup with its own group topology. It admits an ambient
group topology inducing the given topology and making the subgroup open exactly when, for every
ambient element, the domain of partial conjugation is open in the subgroup and conjugation is a
homeomorphism from that domain onto the corresponding inverse overlap. Normality is not required.

Source: Derived here for the abelian topology-extension problem posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §28, Problem 28.1x, printed p. 151.
The nonabelian criterion is not part of the exercise. -/
theorem overlap_iff (i : H →* G) (inj : Injective i) : (∃! T, Extends i T) ↔ ∀ g,
    IsOpen (overlap i g : Set H) ∧ Continuous (partialConj i inj g) ∧
      Continuous (partialConj i inj g).symm := by
  constructor
  · rintro ⟨T,e,_⟩; exact necessary i inj T e
  · intro h; obtain ⟨T,e⟩ := (exists_iff i inj).mpr (sufficient i inj fun g => ⟨(h g).1,(h g).2.1⟩)
    exact ⟨T,e,fun _ k => unique_extension i k e⟩

end Topology.OpenSubgroupExtension
