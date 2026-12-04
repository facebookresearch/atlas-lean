/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.ElementSpecificPersistence
import Mathlib.Tactic

@[expose] public section

open MathlibExt.Topology.TDA MetaMathlibExt
open Domains.Biology.ComputationalBiology.ElementSpecificPersistence
open scoped ENNReal NNReal

namespace DomainsTest.Biology.ComputationalBiology.ElementSpecificPersistence

/-- Element types of three atoms: carbon (`true`) for atoms `0` and `1`, nitrogen (`false`) for
atom `2`. -/
def element (x : Fin 3) : Bool := decide (x ≠ 2)

/-- Dissimilarities `d 0 1 = 1` and `d 0 2 = d 1 2 = 2`, zero on the diagonal. -/
def d (x y : Fin 3) : ℝ≥0∞ := if x = y then 0 else if x = 2 ∨ y = 2 then 2 else 1

/-- Scales `rᵢ = i`. -/
def r (i : ℕ) : ℝ≥0 := i

theorem r_strictMono : StrictMono r := fun _ _ h => by
  simp only [r]
  exact_mod_cast h

/-! ### Selecting no element type -/

instance : IsEmpty {x : Fin 3 // element x ∈ (∅ : Finset Bool)} :=
  ⟨fun x => Finset.notMem_empty _ x.2⟩

theorem cycles_eq_bot_of_isEmpty {V : Type*} [Fintype V] [DecidableEq V] [IsEmpty V]
    (K : PreAbstractSimplicialComplex V) (k : ℕ) : cycles K k = ⊥ := by
  refine eq_bot_iff.2 fun c hc => ?_
  ext s
  by_contra hs
  obtain ⟨v, _⟩ := (K.isRelLowerSet_faces ((Submodule.mem_inf.1 hc).1 s hs).1).1
  exact isEmptyElim v

theorem finrank_persistentHomology_of_isEmpty {V : Type*} [Fintype V] [DecidableEq V]
    [IsEmpty V] (K : ℕ → PreAbstractSimplicialComplex V) (k i p : ℕ) :
    Module.finrank (ZMod 2) (persistentHomology K k i p) = 0 := by
  have h1 : Module.finrank (ZMod 2) (persistentHomology K k i p) +
      Module.finrank (ZMod 2)
        ↥((boundaries (K (i + p)) k ⊓ cycles (K i) k).comap (cycles (K i) k).subtype) =
      Module.finrank (ZMod 2) ↥(cycles (K i) k) :=
    Submodule.finrank_quotient_add_finrank _
  have h3 : Module.finrank (ZMod 2) ↥(cycles (K i) k) = 0 := by
    rw [cycles_eq_bot_of_isEmpty, finrank_bot]
  omega

/-- With no element type selected there are no atoms, hence no bars. -/
theorem elementBarcode_empty (m k : ℕ) : elementBarcode d element ∅ r m k = 0 := by
  simp [elementBarcode, barcode, barMultiplicity, finrank_persistentHomology_of_isEmpty]

/-! ### Selecting the nitrogen atom -/

instance : Unique {x : Fin 3 // element x ∈ ({false} : Finset Bool)} where
  default := ⟨2, by decide⟩
  uniq := by
    rintro ⟨x, hx⟩
    apply Subtype.ext
    revert hx
    fin_cases x <;> decide

/-- A complex on a one-point vertex set that contains the vertex has one component. -/
theorem betti_zero_of_unique {V : Type*} [Fintype V] [DecidableEq V] [Unique V]
    (K : PreAbstractSimplicialComplex V) (hK : ({default} : Finset V) ∈ K) : betti K 0 = 1 := by
  have hcard : ∀ s : Finset V, s.card ≤ 1 := fun s =>
    (Finset.card_le_univ s).trans (by simp)
  have hsingle : ∀ s : Finset V, s ≠ ∅ → s = {default} := fun s hs =>
    Finset.eq_singleton_iff_unique_mem.2 ⟨by
      obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.2 hs
      rwa [Subsingleton.elim t default] at ht, fun x _ => Subsingleton.elim x default⟩
  have hB : boundaries K 0 = ⊥ := by
    refine eq_bot_iff.2 ?_
    rintro _ ⟨c, hc, rfl⟩
    have hc0 : c = 0 := by
      funext s
      by_contra hs
      have := (hc s hs).2
      have := hcard s
      omega
    rw [hc0, map_zero]
    exact Submodule.zero_mem _
  set v : Finset V → ZMod 2 := Pi.single {default} 1 with hvdef
  have hv : v ∈ cycles K 0 := by
    refine Submodule.mem_inf.2 ⟨fun s hs => ?_, LinearMap.mem_ker.2 ?_⟩
    · have : s = {default} := by
        by_contra h
        exact hs (by simp [hvdef, h])
      subst this
      exact ⟨hK, by simp⟩
    · funext τ
      simp only [boundary, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      split_ifs with h
      · rfl
      · refine Finset.sum_eq_zero fun u hu => ?_
        rw [hsingle τ h, Finset.mem_compl, Finset.mem_singleton] at hu
        exact (hu (Subsingleton.elim u default)).elim
  have hZ : Module.finrank (ZMod 2) ↥(cycles K 0) = 1 := by
    refine (finrank_eq_one_iff_of_ne_zero' (⟨v, hv⟩ : cycles K 0) ?_).2 fun w => ⟨w.1 {default}, ?_⟩
    · intro h
      have := congrFun (congrArg Subtype.val h) {default}
      simp [hvdef] at this
    · have hw := (Submodule.mem_inf.1 w.2).1
      ext s
      by_cases hs : s = ∅
      · subst hs
        have : w.1 ∅ = 0 := by
          by_contra h0
          have := (hw ∅ h0).2
          simp at this
        simp [this, hvdef]
      · rw [hsingle s hs]
        simp [hvdef]
  rw [betti, hZ, hB, finrank_bot]

/-- The element-specific complex of the single nitrogen atom at scale `r₁` has one component. -/
theorem betti_nitrogen :
    betti (dissimilarityRips
      (fun a b : {x : Fin 3 // element x ∈ ({false} : Finset Bool)} => d a b) (r 1)) 0 = 1 :=
  betti_zero_of_unique _ ⟨by simp, fun x hx y hy => by
    rw [Finset.mem_singleton] at hx hy
    subst hx hy
    simp [d]⟩

/-- So one bar of the nitrogen barcode contains `r₁`. -/
theorem barcodeRank_nitrogen :
    barcodeRank (elementBarcode d element {false} r 1 0) 0 (r 1) (r 1) = 1 := by
  rw [← betti_eq_barcodeRank_elementBarcode d element {false} r_strictMono le_rfl le_rfl 0]
  exact betti_nitrogen

/-- Selecting the nitrogen atom gives a different barcode from selecting no element type. -/
example : elementBarcode d element {false} r 1 0 ≠ elementBarcode d element ∅ r 1 0 := by
  intro h
  have := barcodeRank_nitrogen
  rw [h, elementBarcode_empty] at this
  simp [barcodeRank] at this

/-- With no element type selected, no bar contains `r₁`. -/
example : barcodeRank (elementBarcode d element ∅ r 1 0) 0 (r 1) (r 1) = 0 := by
  rw [elementBarcode_empty]
  rfl

end DomainsTest.Biology.ComputationalBiology.ElementSpecificPersistence
