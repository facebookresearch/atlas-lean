/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.OrdinarySupportHomotopy
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic

/-! # Comparing the two topologies on finite-support tuples -/
noncomputable section
open Set Function Filter Topology ContinuousMap HomotopyGroup
open scoped RestrictedProduct

namespace WeakProduct
variable {ι : Type*} (X : ι → Type*) [∀ i, TopologicalSpace (X i)] (b : ∀ i, X i)
local notation "W" => RestrictedProduct X (fun i ↦ {b i}) cofinite

/-- **The identity on tuples from the final topology to the ordinary subspace topology.**
The identity on finitely supported tuples is continuous from the finite-subproduct colimit
to the ordinary product subspace.

Source: Derived here to compare the topologies for J. P. May, *A Concise Course in Algebraic
Topology*, University of Chicago Press (1999); page numbers of the author's undated revised online
edition, Ch. 22 §1, pp. 176–177
([PDF](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf)). -/
public def forgetTopology : C(W, ordinary X b) :=
  ⟨fun z ↦ ⟨(z : ∀ i, X i), eventually_cofinite.mp z.2⟩,
  RestrictedProduct.continuous_coe.subtype_mk (fun z ↦ eventually_cofinite.mp z.2)⟩

public theorem forget_bijective : Bijective (forgetTopology X b) := by
  refine ⟨fun _ _ h ↦ DFunLike.coe_injective (congrArg Subtype.val h), ?_⟩
  rintro ⟨v, hv⟩; exact ⟨⟨v, eventually_cofinite.mpr hv⟩, rfl⟩

public theorem forget_base : forgetTopology X b (origin X b) = base X b := by
  apply Subtype.ext; rw [base_val]; exact funext (origin_apply X b)

public theorem forget_read (z : W) (i : ι) : read X b i
    (forgetTopology X b z) = projection X b i z := by rw [read_apply, projection_apply]; rfl

private def change (k : ℕ) :=
  mapOfEqMonoidHom (N := Fin (k + 1)) (forgetTopology X b) (forget_base X b)

private lemma commutes (k : ℕ) (i : ι) (a : π_ (k + 1) W (origin X b)) :
    mapOfEq (read X b i) (read_base X b i) (change X b k a) =
      mapOfEq (projection X b i) (projection_origin X b i) a := by
  have comp : (read X b i).comp (forgetTopology X b) = projection X b i :=
    ContinuousMap.ext (fun z ↦ forget_read X b z i)
  have eq := congrFun (mapOfEq_comp (N := Fin (k + 1)) (read X b i) (forgetTopology X b)
    (read_base X b i) (forget_base X b)) a
  simp only [change, coe_mapOfEqMonoidHom]
  simpa only [comp, Function.comp_apply] using eq.symm

public theorem forget_injective [∀ i, T1Space (X i)] (k : ℕ) :
    Injective (mapOfEqMonoidHom (N := Fin (k + 1)) (forgetTopology X b) (forget_base X b)) := by
  obtain ⟨w, hw⟩ := coordinates X b k
  intro a c eq; apply w.injective; apply RestrictedProduct.ext; intro i
  rw [hw, hw, ← commutes, ← commutes]; exact congrArg (mapOfEq (read X b i) (read_base X b i)) eq

/-- **Changing topology includes precisely the finitely supported homotopy classes.**
For a countable family of pointed $T_1$ spaces, the identity on the underlying tuples from
the final topology to the ordinary product subspace induces an injection in each positive
degree. Its image is exactly the classes for which only finitely many coordinate classes
are nonidentity.

Source: Derived here from the coordinate comparisons for J. P. May, *A Concise Course in Algebraic
Topology*, University of Chicago Press (1999); page numbers of the author's undated revised online
edition, Ch. 22 §1, pp. 176–177
([PDF](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf)). -/
public theorem image [Countable ι] [∀ i, T1Space (X i)] (k : ℕ) :
    let f := mapOfEqMonoidHom (N := Fin (k + 1)) (forgetTopology X b) (forget_base X b)
    Injective f ∧ ∀ a, a ∈ f.range ↔ {i | mapOfEq (read X b i) (read_base X b i) a ≠ 1}.Finite := by
  obtain ⟨w, hw⟩ := coordinates X b k; obtain ⟨e, he⟩ := ordinary_coordinates X b k
  change Injective (change X b k) ∧ _
  constructor
  · exact forget_injective X b k
  · intro a; constructor
    · rintro ⟨c, rfl⟩; have bound := eventually_cofinite.mp (w c).2
      apply bound.subset; intro i hi
      change w c i ≠ 1; rw [hw, ← commutes]; exact hi
    · intro finite
      let z : RestrictedProduct (fun i ↦ π_ (k + 1) (X i) (b i))
          (fun i ↦ ((⊥ : Subgroup (π_ (k + 1) (X i) (b i))) : Set _)) cofinite :=
        ⟨e a, eventually_cofinite.mpr (by change {i | e a i ≠ 1}.Finite; simpa only
          [he] using finite)⟩
      refine ⟨w.symm z, e.injective (funext fun i ↦ ?_)⟩
      rw [he, he]; change mapOfEq _ _ (change X b k _) = _
      rw [commutes, ← hw, w.apply_symm_apply]; exact he a i
/-- **Which winding sequences survive a change of topology?**
For countably many circles the ordinary finite-support subspace has one based fundamental
class for every integer sequence, with the integers read by coordinate winding. Such a
class comes from the finite-subproduct final topology exactly when its winding sequence
has finite support. In particular the all-ones class does not come from it.

Source: Derived here to compare the topologies for J. P. May, *A Concise Course in Algebraic
Topology*, University of Chicago Press (1999); page numbers of the author's undated revised online
edition, Ch. 22 §1, pp. 176–177
([PDF](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf)). -/
public theorem circle_windings :
    let T := fun _ : ℕ ↦ UnitAddCircle
    let b := fun _ : ℕ ↦ (0 : UnitAddCircle)
    let f := mapOfEqMonoidHom (N := Fin 1) (forgetTopology T b) (forget_base T b)
    ∃ e : π_ 1 (ordinary T b) (base T b) ≃* (ℕ → Multiplicative ℤ),
      (∀ a i, (e a i).toAdd = AddCircle.windingNumber (pi1MulEquivFundamentalGroup
        (mapOfEq (read T b i) (read_base T b i) a))) ∧
      (∀ a, a ∈ f.range ↔ {i | (e a i).toAdd ≠ 0}.Finite) ∧
      e.symm (fun _ ↦ Multiplicative.ofAdd (1 : ℤ)) ∉ f.range := by
  intro T b f
  obtain ⟨v, hv⟩ := ordinary_coordinates T b 0
  let w := (pi1MulEquivFundamentalGroup (X := UnitAddCircle) (x := 0)).trans
    (AddCircle.windingNumberIso 0)
  let e := v.trans (MulEquiv.piCongrRight fun _ : ℕ ↦ w)
  have test (a) : a ∈ f.range ↔ {i | (e a i).toAdd ≠ 0}.Finite := by
    have eq : {i | mapOfEq (read T b i) (read_base T b i) a ≠ 1} =
        {i | (e a i).toAdd ≠ 0} := by
      ext i; change ¬ _ = 1 ↔ ¬ w (v a i) = 1
      rw [← hv]; exact not_congr w.map_eq_one_iff.symm
    rw [(image T b 0).2, eq]
  refine ⟨e, fun a i ↦ ?_, test, ?_⟩
  · change (w (v a i)).toAdd = _; rw [hv]; rfl
  · rw [test, e.apply_symm_apply]; simpa using (Set.infinite_univ : (univ : Set ℕ).Infinite)

end WeakProduct
end
