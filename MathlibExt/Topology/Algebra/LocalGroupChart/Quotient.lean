/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.LocalGroupChart.Laws
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Tactic

/-!
# Difference-set and triple-set obstructions in quotient charts
-/

public noncomputable section
open Set Function Topology
open scoped Pointwise
namespace Topology.LocalGroupChart

variable {G : Type*} [AddCommGroup G] (L : AddSubgroup G) (U : Set G)

/-- **Injectivity of the quotient map on a set.** The quotient map $G\to G/L$ is injective on
$U$ exactly when the only element of $L$ in the difference set $U-U$ is $0$. -/
lemma inj_iff : InjOn ((↑) : G → G ⧸ L) U ↔ (U - U) ∩ (L : Set G) ⊆ {0} := by
  constructor
  · rintro h p ⟨⟨x, hx, y, hy, rfl⟩, mem⟩
    exact sub_eq_zero.mpr (h hx hy (QuotientAddGroup.eq_iff_sub_mem.mpr mem))
  · intro h x hx y hy eq; apply sub_eq_zero.mp
    exact h ⟨⟨x, hx, y, hy, rfl⟩, QuotientAddGroup.eq_iff_sub_mem.mp eq⟩

/-- **The inverse product law of a quotient chart is controlled by a triple difference set.**
Let a chart on a subset $U$ of an abelian group send each point to its class modulo a subgroup
$L$. Its inverse preserves sums whose two summands and sum lie in the image exactly when
$(U+U-U)\cap L$ contains no nonzero element. Injectivity of the quotient on $U$ alone is the
weaker test using $U-U$ instead when $U$ contains zero.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §28′4x, Problems 28.19x–20x, printed
p. 154. -/
theorem window_laws [TopologicalSpace G] {V : Set (G ⧸ L)} (e : U ≃ₜ V)
    (read : ∀ x : U, (e x).val = (x.val : G ⧸ L)) :
    preserves (· + ·) (· + ·) e ∧
    (preserves (· + ·) (· + ·) e.symm ↔ (U + U - U) ∩ (L : Set G) ⊆ {0}) ∧
    (InjOn ((↑) : G → G ⧸ L) U ↔ (U - U) ∩ (L : Set G) ⊆ {0}) := by
  have eq (x y z : U) : (e x).val + (e y).val = (e z).val ↔ x.val + y.val - z.val ∈ L := by
    rw [read, read, read, ← QuotientAddGroup.mk_add, QuotientAddGroup.eq_iff_sub_mem]
  refine ⟨fun x y z h => (eq x y z).mpr (by simp [h]), ?_, inj_iff L U⟩
  rw [inverse_iff]; constructor
  · rintro h p ⟨⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩, mem⟩
    exact sub_eq_zero.mpr (h ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ ((eq ..).mpr mem))
  · intro h x y z prod; apply sub_eq_zero.mp
    exact h ⟨⟨_, ⟨x, x.2, y, y.2, rfl⟩, z, z.2, rfl⟩, (eq ..).mp prod⟩

variable [TopologicalSpace G] [SeparatelyContinuousAdd G]

/-- **An injective open window gives a quotient chart with the original projection.**
On an open subset of an abelian topological group where projection modulo a subgroup is
injective, the restriction is a homeomorphism onto its image in the quotient topology.

Source: Derived here for the chart criteria in connection with O. Viro, O. Ivanov, N. Netsvetaev
and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §28′4x, Problems 28.19x–20x, printed
p. 154. -/
def quotient_chart (ho : IsOpen U) (hi : InjOn ((↑) : G → G ⧸ L) U) :
    U ≃ₜ ((↑) : G → G ⧸ L) '' U :=
  let f := U.domRestrict ((↑) : G → G ⧸ L)
  have emb : IsOpenEmbedding f := .of_continuous_injective_isOpenMap
    (QuotientAddGroup.continuous_mk.comp continuous_subtype_val) hi.injective
    (QuotientAddGroup.isOpenMap_coe.domRestrict ho)
  emb.toIsEmbedding.toHomeomorph.trans (.setCongr (range_domRestrict _ U))

/-- **Value of the quotient chart.** `quotient_chart` sends $x$ to its class in $G/L$. -/
lemma quotient_read (ho hi) (x : U) : (quotient_chart L U ho hi x).val = (x.val : G ⧸ L) := by rfl

end Topology.LocalGroupChart
