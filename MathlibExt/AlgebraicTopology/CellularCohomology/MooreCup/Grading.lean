/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularCohomology.MooreCup.Product
public import MathlibExt.Algebra.Homology.CyclicModuleHomology
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Homogeneous classes are native cohomology groups

Slicing a boundary in degree $n$ slices its primitive in degree $n-1$. This is what
identifies the homogeneous part of the quotient ring with cohomology of the graded complex,
without additive extension assumptions at the prime two.
-/

public noncomputable section

open CategoryTheory HomologicalComplex
namespace MooreCup

variable (k : ℤ)

abbrev weight (j : YCell) (i : XCell) : ℤ := ↑(j.deg + i.deg)

def slice (n : ℤ) (x : Co k) : Co k := fun j i => if weight j i = n then x j i else 0

def part (n : ℤ) : AddSubgroup (Co k) where
  carrier := {x | ∀ j i, weight j i ≠ n → x j i = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' hx hy j i h := (add_entry _ _ j i).trans (by rw [hx j i h, hy j i h, add_zero])
  neg_mem' hx j i h := (neg_entry _ j i).trans (by rw [hx j i h, neg_zero])

lemma slice_mem (n : ℤ) (x : Co k) : slice k n x ∈ part k n := by
  intro j i h; exact ite_eq_right h

lemma slice_fix (n : ℤ) (x : part k n) : slice k n x.val = x.val := by
  funext j i; by_cases h : weight j i = n
  · exact ite_eq_left h
  · exact (ite_eq_right h).trans (x.property j i h).symm

lemma slice_d (n : ℤ) (x : Co k) : d (slice k n x) = slice k (n+1) (d x) := by
  funext j i; cases j <;> cases i <;> simp [slice, weight, XCell.deg, YCell.deg,
    d,differential,baseD,parity] <;> split_ifs <;> omega

def partD (n : ℤ) : part k n →ₗ[ℤ] part k (n+1) := AddMonoidHom.toIntLinearMap {
  toFun x := ⟨d x.val, (slice_fix k n x) ▸ (slice_d k n x.val) ▸ slice_mem k (n+1) (d x.val)⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)}

abbrev complex := CochainComplex.of (fun n : ℤ => ModuleCat.of ℤ (part k n))
  (fun n => ModuleCat.ofHom (partD k n)) (fun n => by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro z; exact Subtype.ext (d_laws z.val z.val).1)

lemma complex_d (n m : ℤ) (h : n + 1 = m) (x : (complex k).X n) :
    ((complex k).d n m x).val = d x.val := by
  subst m; rw [show (complex k).d n (n+1) = ModuleCat.ofHom (partD k n) from
    CochainComplex.of_d (fun j => ModuleCat.of ℤ (part k j))
      (fun j => ModuleCat.ofHom (partD k j)) n]
  rfl

def classes (n : ℕ) : AddSubgroup (H k) where
  carrier := {x | Pure k n x}
  zero_mem' := ⟨0, fun _ _ _ => rfl, map_zero _⟩
  add_mem' := by
    rintro x y ⟨v,hv,rfl⟩ ⟨w,hw,rfl⟩; refine ⟨v+w, ?_,map_add _ _ _⟩
    intro j i h; exact (add_entry _ _ j i).trans (by rw [hv _ _ h,hw _ _ h,add_zero])
  neg_mem' := by
    rintro x ⟨v,h,rfl⟩; refine ⟨-v, ?_,map_neg _ _⟩
    intro j i hi; exact (neg_entry _ j i).trans (by rw [h _ _ hi,neg_zero])

lemma mem_classes (n : ℕ) (x : H k) : x ∈ classes k n ↔ Pure k n x := Iff.rfl

abbrev Closed (n : ℕ) := LinearMap.ker ((complex k).d (n : ℤ) (n+1)).hom

def liftCycle (n : ℕ) (z : Closed k n) : cycles k := ⟨z.val.val, by
  have h := congrArg Subtype.val z.property; exact (complex_d k n _ rfl z.val).symm.trans h⟩

private def total (n : ℕ) : Closed k n →ₗ[ℤ] classes k n := AddMonoidHom.toIntLinearMap {
  toFun z := ⟨classOf k (liftCycle k n z), liftCycle k n z,
    fun j i hi => z.val.property j i (by exact_mod_cast hi), rfl⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add (classOf k) (liftCycle k n x) (liftCycle k n y))}

private lemma total_surj (n : ℕ) : Function.Surjective (total k n) := by
  rintro ⟨x,c,hc,rfl⟩
  let v : part k n := ⟨c.val, fun j i h => hc j i (by exact_mod_cast h)⟩
  exact ⟨⟨v, Subtype.ext ((complex_d k n _ rfl v).trans c.property)⟩, rfl⟩

private abbrev π (n : ℕ) := (complex k).moduleCatKerHomologyClass (CochainComplex.next ℤ (n : ℤ))

private lemma kernels (n : ℕ) : LinearMap.ker (π k n) = LinearMap.ker (total k n) := by
  ext z; change π k n z = 0 ↔ total k n z = 0
  have e : π k n z = 0 ↔ ∃ y : (complex k).X ((n : ℤ)-1),
      (complex k).d ((n : ℤ)-1) n y = z.val := by
    unfold π; rw [moduleCatKerHomologyClass_eq_moduleCatHomologyClass]
    exact (complex k).moduleCatHomologyClass_eq_zero_iff (CochainComplex.next ℤ (n : ℤ))
        (Submodule.subtype _) (fun t => t.property) (CochainComplex.prev ℤ (n : ℤ)) z
  rw [e]
  rw [← Subtype.coe_inj]; change _ ↔ classOf k (liftCycle k n z) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]; constructor
  · rintro ⟨v,hv⟩
    exact ⟨v.val, (complex_d k _ _ (by omega) v).symm.trans (congrArg Subtype.val hv)⟩
  · rintro ⟨v,hv⟩
    let m := (n : ℤ)-1
    refine ⟨⟨slice k m v,slice_mem k m v⟩, Subtype.ext ?_⟩
    rw [complex_d k _ _ (by omega)]; change d (slice k m v) = z.val.val
    rw [slice_d, show m+1 = n by dsimp [m]; omega, hv]; exact slice_fix k n z.val

/-- **The homogeneous part of the product ring is the native cellular cohomology group.**
For the fifteen-cell product with the Moore factor, the cohomology in degree $n$ of the
integer cochain complex is additively isomorphic to the subgroup of the quotient ring
represented by homogeneous degree-$n$ cocycles. In particular each boundary has a primitive
of degree $n-1$, also in degree zero where the preceding group is zero.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.6, printed pp. 307–308, for the cellular groups
of the products. The comparison with native cohomology is derived here. -/
def native (n : ℕ) : (complex k).homology (n : ℤ) ≃ₗ[ℤ] classes k n :=
  ((π k n).quotKerEquivOfSurjective ((complex k).moduleCatKerHomologyClass_surjective _)).symm.trans
    ((Submodule.quotEquivOfEq _ _ (kernels k n)).trans ((total k n).quotKerEquivOfSurjective
      (total_surj k n)))

/-- **A native cycle class reads as its integral residue class.** In the fifteen-cell
Moore product complex, take a degree-$n$ cochain killed by the outgoing differential. The
comparison sends its native cohomology class to the class of that same cocycle in the full
integral cycle ring modulo the two-sided ideal of boundaries.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.6, printed pp. 307–308, for the integral cellular
classes. The class-level comparison for arbitrary attachment coefficient is derived here. -/
lemma native_read (n : ℕ) (z : Closed k n) :
    (native k n ((complex k).moduleCatKerHomologyClass (CochainComplex.next ℤ (n : ℤ)) z)).val =
      classOf k (liftCycle k n z) := by
  change ((native k n) (π k n z)).val = _
  unfold native; simp only [LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply]
  change ((total k n).quotKerEquivOfSurjective _ (Submodule.Quotient.mk z)).val = _
  rw [LinearMap.quotKerEquivOfSurjective_apply_mk]; rfl

end MooreCup
