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

/-! ### Direct computations of element-specific barcodes -/

/-- Every bar of a barcode with last index `1` is born at `x₁`. -/
theorem birth_eq_of_mem_barcode {V : Type*} [Fintype V] [DecidableEq V]
    (K : ℕ → PreAbstractSimplicialComplex V) (x : ℕ → ℝ) (k : ℕ) {b : PersistenceBar}
    (hb : b ∈ barcode K x 1 k) : b.birth = x 1 := by
  obtain ⟨a, ha, hb⟩ := Multiset.mem_sum.1 hb
  obtain ⟨c, _, hb⟩ := Multiset.mem_sum.1 hb
  have ha1 : a = 1 := by
    rw [Finset.mem_Ioc] at ha
    omega
  subst ha1
  have hb' := (Multiset.mem_nsmul.1 hb).2
  split_ifs at hb' <;> first
    | (rw [Multiset.mem_singleton] at hb'; subst hb'; rfl)
    | simp at hb'

/-- Every bar of the nitrogen barcode is born at `r₁ = 1`. -/
example : ∀ b ∈ elementBarcode d element {false} r 1 0, b.birth = 1 := fun b hb => by
  rw [birth_eq_of_mem_barcode _ _ _ hb]
  simp [r]

/-- All three atoms. -/
abbrev Atom := {x : Fin 3 // element x ∈ ({true, false} : Finset Bool)}

/-- Atom `0`. -/
def a0 : Atom := ⟨0, by decide⟩

/-- Atom `1`. -/
def a1 : Atom := ⟨1, by decide⟩

/-- Atom `2`. -/
def a2 : Atom := ⟨2, by decide⟩

/-- The elementary chain of a set of atoms. -/
def eA (s : Finset Atom) : Finset Atom → ZMod 2 := Pi.single s 1

/-- The Vietoris–Rips filtration of all three atoms. -/
abbrev F : ℕ → PreAbstractSimplicialComplex Atom :=
  ripsFiltration (fun a b : Atom => d a b) r

theorem boundary_eA (σ τ : Finset Atom) :
    boundary (eA σ) τ = if τ ≠ ∅ ∧ τ ⊆ σ ∧ σ.card = τ.card + 1 then 1 else 0 := by
  simp only [eA, boundary, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h0 : τ = ∅
  · simp [h0]
  simp only [h0, ↓reduceIte, ne_eq, not_false_eq_true, true_and, Pi.single_apply]
  by_cases hc : τ ⊆ σ ∧ σ.card = τ.card + 1
  · rw [ite_eq_left_iff.2 fun h => (h hc).elim]
    obtain ⟨v, hv⟩ : ∃ v, σ \ τ = {v} := by
      apply Finset.card_eq_one.1
      rw [Finset.card_sdiff_of_subset hc.1]
      omega
    have hvσ : v ∈ σ \ τ := by simp [hv]
    rw [Finset.mem_sdiff] at hvσ
    have hins : insert v τ = σ := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset hvσ.1 hc.1
      · rw [Finset.card_insert_of_notMem hvσ.2]
        omega
    rw [Finset.sum_eq_single v]
    · simp [hins]
    · intro b hb hbv
      refine ite_eq_right_iff.2 fun hb2 => ?_
      exfalso
      have : b ∈ σ \ τ := Finset.mem_sdiff.2 ⟨hb2 ▸ Finset.mem_insert_self b τ,
        Finset.mem_compl.1 hb⟩
      rw [hv, Finset.mem_singleton] at this
      exact hbv this
    · intro hv2
      exact (hv2 (Finset.mem_compl.2 hvσ.2)).elim
  · rw [ite_eq_right_iff.2 fun h => (hc h).elim]
    refine Finset.sum_eq_zero fun v hv => ite_eq_right_iff.2 fun hins => (hc ⟨?_, ?_⟩).elim
    · exact hins ▸ Finset.subset_insert v τ
    · rw [← hins, Finset.card_insert_of_notMem (Finset.mem_compl.1 hv)]

theorem boundary_e01 : boundary (eA {a0, a1}) = eA {a0} + eA {a1} := by
  funext τ
  rw [boundary_eA]
  revert τ
  decide

theorem boundary_e12 : boundary (eA {a1, a2}) = eA {a1} + eA {a2} := by
  funext τ
  rw [boundary_eA]
  revert τ
  decide

theorem boundary_e02 : boundary (eA {a0, a2}) = eA {a0} + eA {a2} := by
  funext τ
  rw [boundary_eA]
  revert τ
  decide

/-- A function supported on singletons is a `0`-cycle of a complex containing every vertex. -/
theorem mem_cycles_zero {K : PreAbstractSimplicialComplex Atom} (hK : ∀ v, {v} ∈ K)
    {z : Finset Atom → ZMod 2} (hz : ∀ s, z s ≠ 0 → s.card = 1) : z ∈ cycles K 0 := by
  refine Submodule.mem_inf.2 ⟨fun s hs => ?_, LinearMap.mem_ker.2 ?_⟩
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (hz s hs)
    exact ⟨hK v, rfl⟩
  · funext τ
    simp only [boundary, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    split_ifs with h0
    · rfl
    · refine Finset.sum_eq_zero fun v hv => ?_
      by_contra hne
      have h1 := hz _ hne
      rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hv)] at h1
      exact h0 (Finset.card_eq_zero.1 (by omega))

theorem singleton_mem_F {i : ℕ} (hi : i ≠ 0) (v : Atom) : {v} ∈ F i := by
  simp only [F, ripsFiltration, hi, ↓reduceIte]
  refine ⟨by simp, fun x hx y hy => ?_⟩
  rw [Finset.mem_singleton] at hx hy
  subst hx hy
  simp [d]

theorem e01_mem_F1 : ({a0, a1} : Finset Atom) ∈ F 1 := by
  refine ⟨by simp, fun x hx y hy => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [d, r, a0, a1]

theorem e02_not_mem_F1 : ({a0, a2} : Finset Atom) ∉ F 1 := by
  intro h
  have := h.2 a0 (by simp) a2 (by simp)
  norm_num [d, r, a0, a2] at this

theorem e12_not_mem_F1 : ({a1, a2} : Finset Atom) ∉ F 1 := by
  intro h
  have := h.2 a1 (by simp) a2 (by simp)
  norm_num [d, r, a1, a2] at this

theorem edge_mem_F2 {a b : Atom} : ({a, b} : Finset Atom) ∈ F 2 := by
  refine ⟨by simp, fun x hx y hy => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  have h : ∀ u v : Fin 3, d u v ≤ 2 := by
    intro u v
    simp only [d]
    split_ifs <;> norm_num
  exact (h x y).trans (by simp [r])

theorem chains_zero_eq {K : PreAbstractSimplicialComplex Atom} {z : Finset Atom → ZMod 2}
    (hz : z ∈ chains K 0) : z = z {a0} • eA {a0} + z {a1} • eA {a1} + z {a2} • eA {a2} := by
  have hsing : ∀ s : Finset Atom, s.card = 1 → s = {a0} ∨ s = {a1} ∨ s = {a2} := by decide
  have hoff : ∀ a b c : ZMod 2, ∀ s : Finset Atom, s.card ≠ 1 →
      (a • eA {a0} + b • eA {a1} + c • eA {a2}) s = 0 := by decide
  have hval : ∀ a b c : ZMod 2, (a • eA {a0} + b • eA {a1} + c • eA {a2}) {a0} = a ∧
      (a • eA {a0} + b • eA {a1} + c • eA {a2}) {a1} = b ∧
      (a • eA {a0} + b • eA {a1} + c • eA {a2}) {a2} = c := by decide
  funext s
  obtain ⟨h1, h2, h3⟩ := hval (z {a0}) (z {a1}) (z {a2})
  by_cases hs : s.card = 1
  · rcases hsing s hs with rfl | rfl | rfl
    · exact h1.symm
    · exact h2.symm
    · exact h3.symm
  · rw [hoff _ _ _ s hs]
    by_contra h
    exact hs (hz s h).2

theorem chains_one_eq {K : PreAbstractSimplicialComplex Atom} {c : Finset Atom → ZMod 2}
    (hc : c ∈ chains K 1) :
    c = c {a0, a1} • eA {a0, a1} + c {a1, a2} • eA {a1, a2} + c {a0, a2} • eA {a0, a2} := by
  have hedges : ∀ s : Finset Atom, s.card = 2 → s = {a0, a1} ∨ s = {a1, a2} ∨ s = {a0, a2} := by
    decide
  have hoff : ∀ a b c : ZMod 2, ∀ s : Finset Atom, s.card ≠ 2 →
      (a • eA {a0, a1} + b • eA {a1, a2} + c • eA {a0, a2}) s = 0 := by decide
  have hval : ∀ a b c : ZMod 2, (a • eA {a0, a1} + b • eA {a1, a2} + c • eA {a0, a2}) {a0, a1} = a ∧
      (a • eA {a0, a1} + b • eA {a1, a2} + c • eA {a0, a2}) {a1, a2} = b ∧
      (a • eA {a0, a1} + b • eA {a1, a2} + c • eA {a0, a2}) {a0, a2} = c := by decide
  funext s
  obtain ⟨h1, h2, h3⟩ := hval (c {a0, a1}) (c {a1, a2}) (c {a0, a2})
  by_cases hs : s.card = 2
  · rcases hedges s hs with rfl | rfl | rfl
    · exact h1.symm
    · exact h2.symm
    · exact h3.symm
  · rw [hoff _ _ _ s hs]
    by_contra h
    exact hs (hc s h).2

theorem boundary_chains_one {K : PreAbstractSimplicialComplex Atom} {c : Finset Atom → ZMod 2}
    (hc : c ∈ chains K 1) : boundary c = c {a0, a1} • (eA {a0} + eA {a1}) +
      c {a1, a2} • (eA {a1} + eA {a2}) + c {a0, a2} • (eA {a0} + eA {a2}) := by
  conv_lhs => rw [chains_one_eq hc]
  rw [map_add, map_add, map_smul, map_smul, map_smul, boundary_e01, boundary_e12, boundary_e02]

/-- `dim Hₖ^p(Kᵢ)` from a surjective linear map on `Zₖ(Kᵢ)` whose kernel is `Bₖ(K_{i+p})`. -/
theorem finrank_ph_of_surjective {V : Type*} [Fintype V] [DecidableEq V]
    (K : ℕ → PreAbstractSimplicialComplex V) (k i p : ℕ) {M : Type*} [AddCommGroup M]
    [Module (ZMod 2) M] (φ : ↥(cycles (K i) k) →ₗ[ZMod 2] M) (hs : Function.Surjective φ)
    (hker : ∀ z : ↥(cycles (K i) k), φ z = 0 ↔ z.1 ∈ boundaries (K (i + p)) k) :
    Module.finrank (ZMod 2) (persistentHomology K k i p) = Module.finrank (ZMod 2) M := by
  have hk : LinearMap.ker φ =
      (boundaries (K (i + p)) k ⊓ cycles (K i) k).comap (cycles (K i) k).subtype := by
    ext z
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply,
      Submodule.mem_inf, hker, z.2, and_true]
  exact ((Submodule.quotEquivOfEq _ _ hk.symm).trans
    (LinearMap.quotKerEquivOfSurjective φ hs)).finrank_eq

/-- The coefficient at a set of atoms. -/
def ev (s : Finset Atom) : (Finset Atom → ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj s

/-- Coefficient sums over the two components `{0, 1}` and `{2}` of the complex at scale `1`. -/
def φ₁ (Z : Submodule (ZMod 2) (Finset Atom → ZMod 2)) : ↥Z →ₗ[ZMod 2] ZMod 2 × ZMod 2 :=
  ((ev {a0} + ev {a1}).prod (ev {a2})) ∘ₗ Z.subtype

/-- Coefficient sum over the single component of the complex at scale `2`. -/
def φ₂ (Z : Submodule (ZMod 2) (Finset Atom → ZMod 2)) : ↥Z →ₗ[ZMod 2] ZMod 2 :=
  (ev {a0} + ev {a1} + ev {a2}) ∘ₗ Z.subtype

theorem φ₂_eq_zero_iff {i j : ℕ} (hj : j = 2) (z : ↥(cycles (F i) 0)) :
    φ₂ _ z = 0 ↔ z.1 ∈ boundaries (F j) 0 := by
  subst hj
  have hz := chains_zero_eq (Submodule.mem_inf.1 z.2).1
  have hcalc : φ₂ (cycles (F i) 0) z = z.1 {a0} + z.1 {a1} + z.1 {a2} := rfl
  rw [hcalc]
  constructor
  · intro h0
    have key : ∀ a b c : ZMod 2, a + b + c = 0 →
        a • eA {a0} + b • eA {a1} + c • eA {a2} =
          a • (eA {a0} + eA {a2}) + b • (eA {a1} + eA {a2}) := by decide
    refine ⟨z.1 {a0} • eA {a0, a2} + z.1 {a1} • eA {a1, a2}, ?_, ?_⟩
    · have hmem : ∀ s, (z.1 {a0} • eA {a0, a2} + z.1 {a1} • eA {a1, a2}) s ≠ 0 →
          s = {a0, a2} ∨ s = {a1, a2} := by
        intro s hs
        by_contra h
        push Not at h
        exact hs (by simp [eA, h.1, h.2])
      intro s hs
      rcases hmem s hs with rfl | rfl
      · exact ⟨edge_mem_F2, by decide⟩
      · exact ⟨edge_mem_F2, by decide⟩
    · rw [map_add, map_smul, map_smul, boundary_e02, boundary_e12]
      conv_rhs => rw [hz]
      exact (key _ _ _ h0).symm
  · rintro ⟨c, hc, hcz⟩
    rw [← hcz, boundary_chains_one hc]
    have key : ∀ p q s : ZMod 2,
        (p • (eA {a0} + eA {a1}) + q • (eA {a1} + eA {a2}) + s • (eA {a0} + eA {a2})) {a0} +
        (p • (eA {a0} + eA {a1}) + q • (eA {a1} + eA {a2}) + s • (eA {a0} + eA {a2})) {a1} +
        (p • (eA {a0} + eA {a1}) + q • (eA {a1} + eA {a2}) + s • (eA {a0} + eA {a2})) {a2} =
          0 := by decide
    exact key _ _ _

theorem φ₂_surjective {i : ℕ} (hi : i ≠ 0) : Function.Surjective (φ₂ (cycles (F i) 0)) := by
  intro u
  have hmem : u • eA {a0} ∈ cycles (F i) 0 := by
    refine mem_cycles_zero (singleton_mem_F hi) fun s hs => ?_
    have : s = {a0} := by
      by_contra h
      exact hs (by simp [eA, h])
    rw [this, Finset.card_singleton]
  refine ⟨⟨_, hmem⟩, ?_⟩
  change (u • eA {a0}) {a0} + (u • eA {a0}) {a1} + (u • eA {a0}) {a2} = u
  have key : ∀ u : ZMod 2, (u • eA {a0}) {a0} + (u • eA {a0}) {a1} + (u • eA {a0}) {a2} = u := by
    decide
  exact key u

/-- At scale `1` the atoms `0` and `2` lie in different components, so `dim H₀(K₁) = 2`. -/
theorem finrank_F_11 : Module.finrank (ZMod 2) (persistentHomology F 0 1 0) = 2 := by
  rw [finrank_ph_of_surjective F 0 1 0 (φ₁ _) ?_ ?_]
  · simp
  · intro ⟨u, v⟩
    have hmem : u • eA {a0} + v • eA {a2} ∈ cycles (F 1) 0 := by
      refine mem_cycles_zero (singleton_mem_F one_ne_zero) fun s hs => ?_
      by_contra h
      have hoff : ∀ u v : ZMod 2, ∀ s : Finset Atom, s.card ≠ 1 →
          (u • eA {a0} + v • eA {a2}) s = 0 := by decide
      exact hs (hoff u v s h)
    refine ⟨⟨_, hmem⟩, ?_⟩
    change ((u • eA {a0} + v • eA {a2}) {a0} + (u • eA {a0} + v • eA {a2}) {a1},
      (u • eA {a0} + v • eA {a2}) {a2}) = (u, v)
    have key : ∀ u v : ZMod 2, ((u • eA {a0} + v • eA {a2}) {a0} +
        (u • eA {a0} + v • eA {a2}) {a1}, (u • eA {a0} + v • eA {a2}) {a2}) = (u, v) := by
      decide
    exact key u v
  · intro z
    have hz := chains_zero_eq (Submodule.mem_inf.1 z.2).1
    have hcalc : φ₁ (cycles (F 1) 0) z = (z.1 {a0} + z.1 {a1}, z.1 {a2}) := rfl
    rw [hcalc]
    constructor
    · intro h0
      have key : ∀ a b c : ZMod 2, (a + b, c) = (0, 0) →
          a • eA {a0} + b • eA {a1} + c • eA {a2} = a • (eA {a0} + eA {a1}) := by decide
      refine ⟨z.1 {a0} • eA {a0, a1}, fun s hs => ?_, ?_⟩
      · have : s = {a0, a1} := by
          by_contra h
          exact hs (by simp [eA, h])
        subst this
        exact ⟨e01_mem_F1, by decide⟩
      · rw [map_smul, boundary_e01]
        conv_rhs => rw [hz]
        exact (key _ _ _ h0).symm
    · rintro ⟨c, hc, hcz⟩
      have h12 : c {a1, a2} = 0 := by
        by_contra h
        exact e12_not_mem_F1 (hc _ h).1
      have h02 : c {a0, a2} = 0 := by
        by_contra h
        exact e02_not_mem_F1 (hc _ h).1
      rw [← hcz, boundary_chains_one hc, h12, h02]
      have key : ∀ p : ZMod 2,
          ((p • (eA {a0} + eA {a1}) + (0 : ZMod 2) • (eA {a1} + eA {a2}) +
              (0 : ZMod 2) • (eA {a0} + eA {a2})) {a0} +
            (p • (eA {a0} + eA {a1}) + (0 : ZMod 2) • (eA {a1} + eA {a2}) +
              (0 : ZMod 2) • (eA {a0} + eA {a2})) {a1},
          (p • (eA {a0} + eA {a1}) + (0 : ZMod 2) • (eA {a1} + eA {a2}) +
              (0 : ZMod 2) • (eA {a0} + eA {a2})) {a2}) = (0, 0) := by decide
      exact key _

/-- The two components merge at scale `2`: `dim H₀^1(K₁) = 1`. -/
theorem finrank_F_12 : Module.finrank (ZMod 2) (persistentHomology F 0 1 1) = 1 := by
  rw [finrank_ph_of_surjective F 0 1 1 (φ₂ _) (φ₂_surjective one_ne_zero)
    (φ₂_eq_zero_iff rfl)]
  simp

/-- The complex at scale `2` is connected: `dim H₀(K₂) = 1`. -/
theorem finrank_F_22 : Module.finrank (ZMod 2) (persistentHomology F 0 2 0) = 1 := by
  rw [finrank_ph_of_surjective F 0 2 0 (φ₂ _) (φ₂_surjective two_ne_zero)
    (φ₂_eq_zero_iff rfl)]
  simp

theorem finrank_F_0 (p : ℕ) : Module.finrank (ZMod 2) (persistentHomology F 0 0 p) = 0 := by
  have h1 : Module.finrank (ZMod 2) (persistentHomology F 0 0 p) +
      Module.finrank (ZMod 2)
        ↥((boundaries (F (0 + p)) 0 ⊓ cycles (F 0) 0).comap (cycles (F 0) 0).subtype) =
      Module.finrank (ZMod 2) ↥(cycles (F 0) 0) :=
    Submodule.finrank_quotient_add_finrank _
  have h3 : Module.finrank (ZMod 2) ↥(cycles (F 0) 0) = 0 := by
    have hc : cycles (F 0) 0 = ⊥ := by
      refine eq_bot_iff.2 fun c hc => ?_
      ext s
      by_contra hs
      exact ((Submodule.mem_inf.1 hc).1 s hs).1
    rw [hc, finrank_bot]
  omega

/-- The dimension-`0` barcode of all three atoms with `m = 2` is `{[1, 2), [1, ∞)}`: atoms `0`
and `1` join at scale `1`, atom `2` joins them at scale `2`. -/
example : elementBarcode d element {true, false} r 2 0 =
    {⟨0, 1, ((2 : ℝ) : WithTop ℝ), WithTop.coe_lt_coe.2 one_lt_two⟩,
      ⟨0, 1, ⊤, WithTop.coe_lt_top _⟩} := by
  have h12 : barMultiplicity F 2 0 1 2 = 1 := by
    simp [barMultiplicity, finrank_F_11, finrank_F_12, finrank_F_0]
  have h13 : barMultiplicity F 2 0 1 3 = 1 := by
    simp [barMultiplicity, finrank_F_12, finrank_F_0]
  have h23 : barMultiplicity F 2 0 2 3 = 0 := by
    simp [barMultiplicity, finrank_F_22, finrank_F_12]
  have hI : Finset.Ioc 0 2 = {1, 2} := by decide
  have hJ1 : Finset.Ioc 1 (2 + 1) = {2, 3} := by decide
  have hJ2 : Finset.Ioc 2 (2 + 1) = {3} := by decide
  change barcode F (fun i => (r i : ℝ)) 2 0 = _
  simp [barcode, hI, hJ1, hJ2, h12, h13, h23, r]

end DomainsTest.Biology.ComputationalBiology.ElementSpecificPersistence
