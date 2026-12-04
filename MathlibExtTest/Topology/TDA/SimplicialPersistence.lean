/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.TDA.SimplicialPersistence
public import MathlibExt.Topology.TDA.RipsCech
import Mathlib.Tactic

@[expose] public section

open MathlibExt.Topology.TDA MetaMathlibExt
open scoped ENNReal NNReal

namespace MathlibExtTest.Topology.TDA.SimplicialPersistence

/-! ### Vietoris–Rips complexes of a dissimilarity -/

/-- Three atoms with `d 0 1 = d 1 2 = 1` and `d 0 2 = 3`, which violates the triangle
inequality. -/
def dTri (x y : Fin 3) : ℝ≥0∞ :=
  if x = y then 0 else if (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) then 3 else 1

example : dTri 1 2 + dTri 0 1 < dTri 0 2 := by
  norm_num [dTri]

/-- At scale `1` the pair `{0, 1}` spans an edge. -/
example : ({0, 1} : Finset (Fin 3)) ∈ dissimilarityRips dTri 1 := by
  refine ⟨by simp, fun x hx y hy => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [dTri]

/-- At scale `1` the pair `{0, 2}` at dissimilarity `3` spans no edge. -/
example : ({0, 2} : Finset (Fin 3)) ∉ dissimilarityRips dTri 1 := by
  intro h
  have := h.2 0 (by simp) 2 (by simp)
  norm_num [dTri] at this

/-- At scale `3` the three atoms span a triangle. -/
example : ({0, 1, 2} : Finset (Fin 3)) ∈ dissimilarityRips dTri 3 := by
  refine ⟨by simp, fun x _ y _ => ?_⟩
  fin_cases x <;> fin_cases y <;> norm_num [dTri]

/-- A dissimilarity with a positive diagonal leaves out the vertices at smaller scales. -/
example : ({0} : Finset (Fin 3)) ∉ dissimilarityRips (fun _ _ => 2) 1 := by
  intro h
  have := h.2 0 (by simp) 0 (by simp)
  norm_num at this

/-- The empty set is never a face. -/
example (r : ℝ≥0) : (∅ : Finset (Fin 3)) ∉ dissimilarityRips dTri r :=
  fun h => Finset.not_nonempty_empty h.1

example : dissimilarityRips dTri 1 ≤ dissimilarityRips dTri 3 :=
  dissimilarityRips_mono dTri (by norm_num)

/-- The triangle is not a face at scale `1`, so the inclusion of scales `1 ≤ 3` is strict. -/
example : dissimilarityRips dTri 3 ≠ dissimilarityRips dTri 1 := by
  intro h
  have h3 : ({0, 1, 2} : Finset (Fin 3)) ∈ dissimilarityRips dTri 3 := by
    refine ⟨by simp, fun x _ y _ => ?_⟩
    fin_cases x <;> fin_cases y <;> norm_num [dTri]
  rw [h] at h3
  have := h3.2 0 (by simp) 2 (by simp)
  norm_num [dTri] at this

/-- On a metric space, the extended distance gives the metric Vietoris–Rips complex of
`MathlibExt.Topology.TDA.RipsCech` at every nonnegative scale. -/
example {M : Type*} [PseudoMetricSpace M] (ε : ℝ≥0) :
    (ripsComplex (ε : ℝ) : PreAbstractSimplicialComplex M) =
      dissimilarityRips (fun x y : M => edist x y) ε := by
  refine SetLike.ext fun s =>
    and_congr_right fun _ => forall₂_congr fun x _ => forall₂_congr fun y _ => ?_
  change dist x y ≤ ε ↔ edist x y ≤ ε
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_le_ofReal_iff ε.coe_nonneg).symm

/-- The filtration starts from the empty complex and then follows the scales. -/
example (r : ℕ → ℝ≥0) : ripsFiltration dTri r 0 = ⊥ := rfl

example (r : ℕ → ℝ≥0) : ripsFiltration dTri r 2 = dissimilarityRips dTri (r 2) := rfl

example : ({0} : Finset (Fin 3)) ∉ ripsFiltration dTri (fun _ => 1) 0 := fun h => h

example : ({0} : Finset (Fin 3)) ∈ ripsFiltration dTri (fun _ => 1) 1 := by
  refine ⟨by simp, fun x hx y hy => ?_⟩
  simp only [Finset.mem_singleton] at hx hy
  subst hx hy
  simp [dTri]

/-! ### Chains, boundaries and cycles over `ℤ₂` on three vertices -/

/-- The elementary chain of a finite set of vertices. -/
def e (s : Finset (Fin 3)) : Finset (Fin 3) → ZMod 2 := Pi.single s 1

/-- The hollow triangle: every nonempty set of at most two of the three vertices. -/
def hollow : PreAbstractSimplicialComplex (Fin 3) where
  faces := {s | s.Nonempty ∧ s.card ≤ 2}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ hts htne => ⟨htne, (Finset.card_le_card hts).trans hs.2⟩⟩

/-- The cycle around the triangle. -/
def z : Finset (Fin 3) → ZMod 2 := e {0, 1} + e {1, 2} + e {0, 2}

/-- The boundary of an elementary chain `σ` at `τ`: `1` exactly when `τ` is a nonempty face of
`σ` with one vertex less. -/
theorem boundary_single {V : Type*} [Fintype V] [DecidableEq V] (σ τ : Finset V) :
    boundary (Pi.single σ (1 : ZMod 2)) τ =
      if τ ≠ ∅ ∧ τ ⊆ σ ∧ σ.card = τ.card + 1 then 1 else 0 := by
  simp only [boundary, LinearMap.coe_mk, AddHom.coe_mk]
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

/-- The boundary of an edge is the sum of its two endpoints. -/
theorem boundary_edge : boundary (e {0, 1}) = e {0} + e {1} := by
  funext τ
  rw [e, boundary_single]
  revert τ
  decide

/-- The boundary of a vertex is `0`. -/
example : boundary (e {0}) = 0 := by
  funext τ
  revert τ
  decide +kernel

example : boundary (e {0, 1}) ≠ e {0} := by
  rw [boundary_edge]
  intro h
  have := congrFun h {1}
  revert this
  decide +kernel

/-- The boundary of the triangle is the cycle around it. -/
theorem boundary_triangle : boundary (e {0, 1, 2}) = z := by
  funext τ
  rw [e, boundary_single]
  revert τ
  decide

example : boundary (boundary (e {0, 1, 2})) = 0 := boundary_boundary _

theorem z_mem_chains_hollow : z ∈ chains hollow 1 := by
  have h : ∀ s, z s ≠ 0 → s.Nonempty ∧ s.card ≤ 2 ∧ s.card = 1 + 1 := by decide +kernel
  intro s hs
  obtain ⟨h1, h2, h3⟩ := h s hs
  exact ⟨⟨h1, h2⟩, h3⟩

/-- An edge is a `1`-chain of the hollow triangle but not a `0`-chain. -/
example : e {0, 1} ∈ chains hollow 1 := by
  have h : ∀ s, e {0, 1} s ≠ 0 → s.Nonempty ∧ s.card ≤ 2 ∧ s.card = 1 + 1 := by decide +kernel
  intro s hs
  obtain ⟨h1, h2, h3⟩ := h s hs
  exact ⟨⟨h1, h2⟩, h3⟩

example : e {0, 1} ∉ chains hollow 0 := by
  intro h
  have := (h {0, 1} (by decide +kernel)).2
  revert this
  decide

/-- The triangle is not a `2`-chain of the hollow triangle. -/
example : e {0, 1, 2} ∉ chains hollow 2 := by
  intro h
  have := (h {0, 1, 2} (by decide +kernel)).1.2
  revert this
  decide

/-- The cycle around the hollow triangle is a `1`-cycle. -/
theorem z_mem_cycles_hollow : z ∈ cycles hollow 1 := by
  refine Submodule.mem_inf.2 ⟨z_mem_chains_hollow, LinearMap.mem_ker.2 ?_⟩
  rw [← boundary_triangle]
  exact boundary_boundary _

/-- A single edge is not a cycle: its boundary is the sum of its endpoints. -/
example : e {0, 1} ∉ cycles hollow 1 := by
  intro h
  have h0 := LinearMap.mem_ker.1 (Submodule.mem_inf.1 h).2
  rw [boundary_edge] at h0
  have := congrFun h0 {0}
  revert this
  decide +kernel

/-- The cycle around the triangle bounds in the full triangle. -/
example : z ∈ boundaries (⊤ : PreAbstractSimplicialComplex (Fin 3)) 1 := by
  refine ⟨e {0, 1, 2}, fun s hs => ?_, boundary_triangle⟩
  have h : ∀ s, e {0, 1, 2} s ≠ 0 → s.Nonempty ∧ s.card = 2 + 1 := by decide +kernel
  exact h s hs

/-- The hollow triangle has no `2`-chains, so its cycle around the triangle does not bound. -/
example : z ∉ boundaries hollow 1 := by
  rintro ⟨c, hc, hcz⟩
  have hc0 : c = 0 := by
    funext s
    by_contra hs
    have := hc s hs
    have h2 := this.1.2
    omega
  rw [hc0, map_zero] at hcz
  have := congrFun hcz {0, 1}
  revert this
  decide +kernel

/-! ### Betti numbers, persistent homology and barcodes of a point -/

/-- The elementary chain of the unique vertex. -/
def pt : Finset Unit → ZMod 2 := Pi.single {()} 1

theorem pt_mem_cycles : pt ∈ cycles (⊤ : PreAbstractSimplicialComplex Unit) 0 := by
  refine Submodule.mem_inf.2 ⟨fun s hs => ?_, LinearMap.mem_ker.2 ?_⟩
  · have h : ∀ s, pt s ≠ 0 → s.Nonempty ∧ s.card = 0 + 1 := by decide +kernel
    exact h s hs
  · funext τ
    revert τ
    decide +kernel

theorem finrank_cycles_point :
    Module.finrank (ZMod 2) (cycles (⊤ : PreAbstractSimplicialComplex Unit) 0) = 1 := by
  refine (finrank_eq_one_iff_of_ne_zero' (⟨pt, pt_mem_cycles⟩ :
    cycles (⊤ : PreAbstractSimplicialComplex Unit) 0) ?_).2 fun w => ⟨w.1 {()}, ?_⟩
  · intro h
    have := congrFun (congrArg Subtype.val h) {()}
    revert this
    decide +kernel
  · ext s
    have hw := (Submodule.mem_inf.1 w.2).1
    rcases Finset.eq_empty_or_nonempty s with rfl | hs
    · have : w.1 ∅ = 0 := by
        by_contra h0
        have := (hw ∅ h0).2
        simp at this
      simp [this, pt]
    · have : s = {()} := Finset.eq_singleton_iff_unique_mem.2 ⟨by
        obtain ⟨u, hu⟩ := hs
        simpa using hu, fun x _ => rfl⟩
      subst this
      simp [pt]

theorem chains_point_one : chains (⊤ : PreAbstractSimplicialComplex Unit) 1 = ⊥ := by
  refine eq_bot_iff.2 fun c hc => ?_
  ext s
  by_contra hs
  have := (hc s hs).2
  have := Finset.card_le_univ s
  simp at this
  omega

theorem boundaries_point_zero : boundaries (⊤ : PreAbstractSimplicialComplex Unit) 0 = ⊥ := by
  rw [boundaries, chains_point_one, Submodule.map_bot]

theorem cycles_point_one : cycles (⊤ : PreAbstractSimplicialComplex Unit) 1 = ⊥ :=
  eq_bot_iff.2 fun _ hc => by
    rw [← chains_point_one]
    exact (Submodule.mem_inf.1 hc).1

/-- A point has one component. -/
theorem betti_point_zero : betti (⊤ : PreAbstractSimplicialComplex Unit) 0 = 1 := by
  rw [betti, finrank_cycles_point, boundaries_point_zero, finrank_bot]

/-- A point has no loops. -/
theorem betti_point_one : betti (⊤ : PreAbstractSimplicialComplex Unit) 1 = 0 := by
  rw [betti, cycles_point_one, finrank_bot, Nat.zero_sub]

/-- The empty complex has no homology. -/
example (k : ℕ) : betti (⊥ : PreAbstractSimplicialComplex Unit) k = 0 := by
  have : cycles (⊥ : PreAbstractSimplicialComplex Unit) k = ⊥ := by
    refine eq_bot_iff.2 fun c hc => ?_
    ext s
    by_contra hs
    exact ((Submodule.mem_inf.1 hc).1 s hs).1
  rw [betti, this, finrank_bot, Nat.zero_sub]

/-- The filtration `∅ ⊂ point ⊂ point ⊂ ⋯`. -/
def ptFiltration (i : ℕ) : PreAbstractSimplicialComplex Unit := if i = 0 then ⊥ else ⊤

theorem ptFiltration_mono : Monotone ptFiltration := by
  intro p q hpq
  by_cases hp : p = 0
  · simp [ptFiltration, hp]
  · have hq : q ≠ 0 := by omega
    simp [ptFiltration, hp, hq]

/-- Filtration values `xᵢ = i`. -/
def xs (i : ℕ) : ℝ := i

theorem xs_strictMono : StrictMono xs := fun _ _ h => Nat.cast_lt.2 h

theorem cycles_bot_zero (k : ℕ) : cycles (⊥ : PreAbstractSimplicialComplex Unit) k = ⊥ := by
  refine eq_bot_iff.2 fun c hc => ?_
  ext s
  by_contra hs
  exact ((Submodule.mem_inf.1 hc).1 s hs).1

/-- The point born at `x₁` is alive in every later stage: `dim H₀^p(K₁) = 1`. -/
theorem finrank_persistentHomology_point (p : ℕ) :
    Module.finrank (ZMod 2) (persistentHomology ptFiltration 0 1 p) = 1 := by
  have h1 : Module.finrank (ZMod 2) (persistentHomology ptFiltration 0 1 p) +
      Module.finrank (ZMod 2) ↥((boundaries (ptFiltration (1 + p)) 0 ⊓
        cycles (ptFiltration 1) 0).comap (cycles (ptFiltration 1) 0).subtype) =
      Module.finrank (ZMod 2) ↥(cycles (ptFiltration 1) 0) :=
    Submodule.finrank_quotient_add_finrank _
  have h2 := (Submodule.comapSubtypeEquivOfLe (inf_le_right : boundaries (ptFiltration (1 + p)) 0 ⊓
    cycles (ptFiltration 1) 0 ≤ cycles (ptFiltration 1) 0)).finrank_eq
  have h3 : Module.finrank (ZMod 2) ↥(cycles (ptFiltration 1) 0) = 1 := finrank_cycles_point
  have h4 : Module.finrank (ZMod 2) ↥(boundaries (ptFiltration (1 + p)) 0 ⊓
      cycles (ptFiltration 1) 0) = 0 := by
    have hKp : ptFiltration (1 + p) = ⊤ := by simp [ptFiltration]
    rw [hKp, boundaries_point_zero, bot_inf_eq, finrank_bot]
  omega

/-- The point is alive at every stage `Kᵢ` with `i ≥ 1`: `dim H₀^p(Kᵢ) = 1`. -/
theorem finrank_persistentHomology_point_of_ne_zero {i : ℕ} (hi : i ≠ 0) (p : ℕ) :
    Module.finrank (ZMod 2) (persistentHomology ptFiltration 0 i p) = 1 := by
  have h1 : Module.finrank (ZMod 2) (persistentHomology ptFiltration 0 i p) +
      Module.finrank (ZMod 2) ↥((boundaries (ptFiltration (i + p)) 0 ⊓
        cycles (ptFiltration i) 0).comap (cycles (ptFiltration i) 0).subtype) =
      Module.finrank (ZMod 2) ↥(cycles (ptFiltration i) 0) :=
    Submodule.finrank_quotient_add_finrank _
  have h2 := (Submodule.comapSubtypeEquivOfLe (inf_le_right : boundaries (ptFiltration (i + p)) 0 ⊓
    cycles (ptFiltration i) 0 ≤ cycles (ptFiltration i) 0)).finrank_eq
  have h3 : Module.finrank (ZMod 2) ↥(cycles (ptFiltration i) 0) = 1 := by
    have hKi : ptFiltration i = ⊤ := by simp [ptFiltration, hi]
    rw [hKi, finrank_cycles_point]
  have h4 : Module.finrank (ZMod 2) ↥(boundaries (ptFiltration (i + p)) 0 ⊓
      cycles (ptFiltration i) 0) = 0 := by
    have hKp : ptFiltration (i + p) = ⊤ := by simp [ptFiltration, hi]
    rw [hKp, boundaries_point_zero, bot_inf_eq, finrank_bot]
  omega

/-- Nothing is born at the empty stage `K₀`: `dim H₀^p(K₀) = 0`. -/
theorem finrank_persistentHomology_empty (k p : ℕ) :
    Module.finrank (ZMod 2) (persistentHomology ptFiltration k 0 p) = 0 := by
  have h1 : Module.finrank (ZMod 2) (persistentHomology ptFiltration k 0 p) +
      Module.finrank (ZMod 2) ↥((boundaries (ptFiltration (0 + p)) k ⊓
        cycles (ptFiltration 0) k).comap (cycles (ptFiltration 0) k).subtype) =
      Module.finrank (ZMod 2) ↥(cycles (ptFiltration 0) k) :=
    Submodule.finrank_quotient_add_finrank _
  have h3 : Module.finrank (ZMod 2) ↥(cycles (ptFiltration 0) k) = 0 := by
    have : ptFiltration 0 = ⊥ := rfl
    rw [this, cycles_bot_zero, finrank_bot]
  omega

/-- A point has no `1`-dimensional persistent homology. -/
theorem finrank_persistentHomology_point_one (i p : ℕ) :
    Module.finrank (ZMod 2) (persistentHomology ptFiltration 1 i p) = 0 := by
  have h1 : Module.finrank (ZMod 2) (persistentHomology ptFiltration 1 i p) +
      Module.finrank (ZMod 2) ↥((boundaries (ptFiltration (i + p)) 1 ⊓
        cycles (ptFiltration i) 1).comap (cycles (ptFiltration i) 1).subtype) =
      Module.finrank (ZMod 2) ↥(cycles (ptFiltration i) 1) :=
    Submodule.finrank_quotient_add_finrank _
  have h3 : Module.finrank (ZMod 2) ↥(cycles (ptFiltration i) 1) = 0 := by
    by_cases hi : i = 0
    · have : ptFiltration i = ⊥ := by simp [ptFiltration, hi]
      rw [this, cycles_bot_zero, finrank_bot]
    · have : ptFiltration i = ⊤ := by simp [ptFiltration, hi]
      rw [this, cycles_point_one, finrank_bot]
  omega

/-- One bar `[x₁, x₂)` would need a death at `x₂`; the point never dies, so the barcode in
dimension `0` of `∅ ⊂ point` with last index `1` is the single bar `[x₁, ∞)`. -/
theorem barcode_point : barcode ptFiltration xs 1 0 = {⟨0, xs 1, ⊤, WithTop.coe_lt_top _⟩} := by
  have hμ : barMultiplicity ptFiltration 1 0 1 2 = 1 := by
    change (((if 1 ≤ 1 then (Module.finrank (ZMod 2) (persistentHomology ptFiltration 0 1 0) : ℤ)
      else 0) - (if 2 ≤ 1 then _ else 0) -
      (if 1 ≤ 1 then (Module.finrank (ZMod 2) (persistentHomology ptFiltration 0 0 1) : ℤ)
      else 0) + (if 2 ≤ 1 then _ else 0)).toNat = 1)
    rw [finrank_persistentHomology_point 0, finrank_persistentHomology_empty 0 1]
    norm_num
  have hI : Finset.Ioc 0 1 = {1} := by decide
  have hJ : Finset.Ioc 1 (1 + 1) = {2} := by decide
  simp [barcode, hI, hJ, hμ]

/-- The bar of the point contains `x₁` and every later value, but not `x₀`. -/
example : barcodeRank (barcode ptFiltration xs 1 0) 0 (xs 1) (xs 1) = 1 := by
  rw [barcode_point]
  simp [barcodeRank, Multiset.filter_singleton]

example : barcodeRank (barcode ptFiltration xs 1 0) 0 (xs 0) (xs 0) = 0 := by
  rw [barcode_point]
  simp [barcodeRank, Multiset.filter_singleton, xs]

/-- Bars of degree `1` are not counted in degree `0`. -/
example : barcodeRank (barcode ptFiltration xs 1 0) 1 (xs 1) (xs 1) = 0 := by
  rw [barcode_point]
  simp [barcodeRank]

/-- A point has no loops, so its barcode in dimension `1` is empty. -/
example : barcode ptFiltration xs 1 1 = 0 := by
  simp [barcode, barMultiplicity, finrank_persistentHomology_point_one]

/-- The bar multiplicities of the point in dimension `0`: one essential bar born at `x₁`. -/
example : barMultiplicity ptFiltration 1 0 1 2 = 1 := by
  change (((if 1 ≤ 1 then (Module.finrank (ZMod 2) (persistentHomology ptFiltration 0 1 0) : ℤ)
    else 0) - (if 2 ≤ 1 then _ else 0) -
    (if 1 ≤ 1 then (Module.finrank (ZMod 2) (persistentHomology ptFiltration 0 0 1) : ℤ)
    else 0) + (if 2 ≤ 1 then _ else 0)).toNat = 1)
  rw [finrank_persistentHomology_point 0, finrank_persistentHomology_empty 0 1]
  norm_num

example : barMultiplicity ptFiltration 1 1 1 2 = 0 := by
  simp [barMultiplicity, finrank_persistentHomology_point_one]

/-- With last index `2`, no bar of the point is born at `x₂`. -/
example : barMultiplicity ptFiltration 2 0 2 3 = 0 := by
  simp [barMultiplicity, finrank_persistentHomology_point_of_ne_zero]

/-- The Betti number of the point is the number of bars containing `x₁`. -/
example : betti (ptFiltration 1) 0 = barcodeRank (barcode ptFiltration xs 1 0) 0 (xs 1) (xs 1) :=
  betti_eq_barcodeRank ptFiltration_mono rfl xs_strictMono (le_refl 1) 0

/-- Persistent homology of the point: alive from `K₁` on, absent at `K₀`. -/
example : Module.finrank (ZMod 2) (persistentHomology ptFiltration 0 1 3) = 1 :=
  finrank_persistentHomology_point 3

example : Module.finrank (ZMod 2) (persistentHomology ptFiltration 0 0 3) = 0 :=
  finrank_persistentHomology_empty 0 3

/-! ### A loop born in the hollow triangle and filled by the triangle -/

theorem boundary_edge12 : boundary (e {1, 2}) = e {1} + e {2} := by
  funext τ
  rw [e, boundary_single]
  revert τ
  decide

theorem boundary_edge02 : boundary (e {0, 2}) = e {0} + e {2} := by
  funext τ
  rw [e, boundary_single]
  revert τ
  decide

theorem z_ne_zero : z ≠ 0 := by
  intro h
  have := congrFun h {0, 1}
  revert this
  decide

/-- Every `1`-cycle of a complex on three vertices is a multiple of the cycle around the
triangle. -/
theorem cycles_le_span (K : PreAbstractSimplicialComplex (Fin 3)) :
    cycles K 1 ≤ Submodule.span (ZMod 2) {z} := by
  intro w hw
  obtain ⟨hch, hker⟩ := Submodule.mem_inf.1 hw
  have hw0 := LinearMap.mem_ker.1 hker
  have hedges : ∀ s : Finset (Fin 3), s.card = 2 → s = {0, 1} ∨ s = {1, 2} ∨ s = {0, 2} := by
    decide
  have hoff : ∀ a b c : ZMod 2, ∀ s : Finset (Fin 3), s.card ≠ 2 →
      (a • e {0, 1} + b • e {1, 2} + c • e {0, 2}) s = 0 := by
    decide
  have hval : ∀ a b c : ZMod 2, (a • e {0, 1} + b • e {1, 2} + c • e {0, 2}) {0, 1} = a ∧
      (a • e {0, 1} + b • e {1, 2} + c • e {0, 2}) {1, 2} = b ∧
      (a • e {0, 1} + b • e {1, 2} + c • e {0, 2}) {0, 2} = c := by
    decide
  have hwe : w = w {0, 1} • e {0, 1} + w {1, 2} • e {1, 2} + w {0, 2} • e {0, 2} := by
    funext s
    obtain ⟨h1, h2, h3⟩ := hval (w {0, 1}) (w {1, 2}) (w {0, 2})
    by_cases hs : s.card = 2
    · rcases hedges s hs with rfl | rfl | rfl
      · exact h1.symm
      · exact h2.symm
      · exact h3.symm
    · rw [hoff _ _ _ s hs]
      by_contra h
      exact hs (hch s h).2
  have hbd : ∀ a b c : ZMod 2,
      a • (e {0} + e {1}) + b • (e {1} + e {2}) + c • (e {0} + e {2}) = 0 →
      a • e {0, 1} + b • e {1, 2} + c • e {0, 2} = a • z := by
    decide
  rw [hwe, map_add, map_add, map_smul, map_smul, map_smul, boundary_edge, boundary_edge12,
    boundary_edge02] at hw0
  rw [hwe]
  exact Submodule.mem_span_singleton.2 ⟨_, (hbd _ _ _ hw0).symm⟩

theorem cycles_hollow : cycles hollow 1 = Submodule.span (ZMod 2) {z} :=
  le_antisymm (cycles_le_span hollow)
    ((Submodule.span_singleton_le_iff_mem _ _).2 z_mem_cycles_hollow)

theorem boundaries_top : boundaries (⊤ : PreAbstractSimplicialComplex (Fin 3)) 1 =
    Submodule.span (ZMod 2) {z} := by
  refine le_antisymm ((boundaries_le_cycles _ _).trans (cycles_le_span _))
    ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
  refine ⟨e {0, 1, 2}, fun s hs => ?_, boundary_triangle⟩
  have h : ∀ s, e {0, 1, 2} s ≠ 0 → s.Nonempty ∧ s.card = 2 + 1 := by decide
  exact h s hs

theorem boundaries_hollow : boundaries hollow 1 = ⊥ := by
  refine eq_bot_iff.2 ?_
  rintro _ ⟨c, hc, rfl⟩
  have hc0 : c = 0 := by
    funext s
    by_contra hs
    have := hc s hs
    have h2 := this.1.2
    omega
  rw [hc0, map_zero]
  exact Submodule.zero_mem _

theorem cycles_top : cycles (⊤ : PreAbstractSimplicialComplex (Fin 3)) 1 =
    Submodule.span (ZMod 2) {z} :=
  le_antisymm (cycles_le_span ⊤) (boundaries_top ▸ boundaries_le_cycles _ _)

/-- The filtration `∅ ⊂ hollow triangle ⊂ triangle`. -/
def triFiltration (i : ℕ) : PreAbstractSimplicialComplex (Fin 3) :=
  if i = 0 then ⊥ else if i = 1 then hollow else ⊤

theorem triFiltration_mono : Monotone triFiltration := by
  intro p q hpq
  by_cases hp : p = 0
  · simp [triFiltration, hp]
  by_cases hq1 : q = 1
  · have : p = 1 := by omega
    subst this hq1
    exact le_rfl
  · have hq : q ≠ 0 := by omega
    simp only [triFiltration, hq, hq1, ↓reduceIte]
    exact le_top

/-- `dim Hₖ^p(Kᵢ) = dim Zₖ(Kᵢ) - dim (Bₖ(K_{i+p}) ∩ Zₖ(Kᵢ))`. -/
theorem finrank_ph {V : Type*} [Fintype V] [DecidableEq V]
    (K : ℕ → PreAbstractSimplicialComplex V) (k i p : ℕ) :
    (Module.finrank (ZMod 2) (persistentHomology K k i p) : ℤ) =
      Module.finrank (ZMod 2) ↥(cycles (K i) k) -
        Module.finrank (ZMod 2) ↥(boundaries (K (i + p)) k ⊓ cycles (K i) k) := by
  have h1 : Module.finrank (ZMod 2) (persistentHomology K k i p) +
      Module.finrank (ZMod 2)
        ↥((boundaries (K (i + p)) k ⊓ cycles (K i) k).comap (cycles (K i) k).subtype) =
      Module.finrank (ZMod 2) ↥(cycles (K i) k) :=
    Submodule.finrank_quotient_add_finrank _
  have h2 := (Submodule.comapSubtypeEquivOfLe
    (inf_le_right : boundaries (K (i + p)) k ⊓ cycles (K i) k ≤ cycles (K i) k)).finrank_eq
  omega

theorem finrank_span_z : Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) {z}) = 1 :=
  finrank_span_singleton z_ne_zero

/-- The loop is a class of the hollow triangle: `dim H₁(K₁) = 1`. -/
theorem finrank_tri_11 :
    Module.finrank (ZMod 2) (persistentHomology triFiltration 1 1 0) = 1 := by
  have h := finrank_ph triFiltration 1 1 0
  have hK : triFiltration (1 + 0) = hollow := rfl
  have hK1 : triFiltration 1 = hollow := rfl
  have h3 : Module.finrank (ZMod 2) ↥(cycles (triFiltration 1) 1) = 1 := by
    rw [hK1, cycles_hollow, finrank_span_z]
  have h4 : Module.finrank (ZMod 2) ↥(boundaries (triFiltration (1 + 0)) 1 ⊓
      cycles (triFiltration 1) 1) = 0 := by
    rw [hK, boundaries_hollow, bot_inf_eq, finrank_bot]
  omega

/-- The loop dies when the triangle is added: `dim H₁^1(K₁) = 0`. -/
theorem finrank_tri_12 :
    Module.finrank (ZMod 2) (persistentHomology triFiltration 1 1 1) = 0 := by
  have h := finrank_ph triFiltration 1 1 1
  have hK : triFiltration (1 + 1) = ⊤ := rfl
  have hK1 : triFiltration 1 = hollow := rfl
  have h3 : Module.finrank (ZMod 2) ↥(cycles (triFiltration 1) 1) = 1 := by
    rw [hK1, cycles_hollow, finrank_span_z]
  have h4 : Module.finrank (ZMod 2) ↥(boundaries (triFiltration (1 + 1)) 1 ⊓
      cycles (triFiltration 1) 1) = 1 := by
    rw [hK, hK1, boundaries_top, cycles_hollow, inf_idem, finrank_span_z]
  omega

/-- The triangle has no loops: `dim H₁(K₂) = 0`. -/
theorem finrank_tri_22 :
    Module.finrank (ZMod 2) (persistentHomology triFiltration 1 2 0) = 0 := by
  have h := finrank_ph triFiltration 1 2 0
  have hK : triFiltration (2 + 0) = ⊤ := rfl
  have hK2 : triFiltration 2 = ⊤ := rfl
  have h3 : Module.finrank (ZMod 2) ↥(cycles (triFiltration 2) 1) = 1 := by
    rw [hK2, cycles_top, finrank_span_z]
  have h4 : Module.finrank (ZMod 2) ↥(boundaries (triFiltration (2 + 0)) 1 ⊓
      cycles (triFiltration 2) 1) = 1 := by
    rw [hK, boundaries_top, cycles_top, inf_idem, finrank_span_z]
  omega

theorem finrank_tri_0 (p : ℕ) :
    Module.finrank (ZMod 2) (persistentHomology triFiltration 1 0 p) = 0 := by
  have h := finrank_ph triFiltration 1 0 p
  have hK : triFiltration 0 = ⊥ := rfl
  have hc : cycles (⊥ : PreAbstractSimplicialComplex (Fin 3)) 1 = ⊥ := by
    refine eq_bot_iff.2 fun c hc => ?_
    ext s
    by_contra hs
    exact ((Submodule.mem_inf.1 hc).1 s hs).1
  have h3 : Module.finrank (ZMod 2) ↥(cycles (triFiltration 0) 1) = 0 := by
    rw [hK, hc, finrank_bot]
  omega

/-- The loop gives one finite bar `[x₁, x₂)` and no essential bar. -/
theorem barMultiplicity_tri_12 : barMultiplicity triFiltration 2 1 1 2 = 1 := by
  simp [barMultiplicity, finrank_tri_11, finrank_tri_12, finrank_tri_0]

theorem barMultiplicity_tri_13 : barMultiplicity triFiltration 2 1 1 3 = 0 := by
  simp [barMultiplicity, finrank_tri_12, finrank_tri_0]

theorem barMultiplicity_tri_23 : barMultiplicity triFiltration 2 1 2 3 = 0 := by
  simp [barMultiplicity, finrank_tri_22, finrank_tri_12]

/-- The barcode in dimension `1` of `∅ ⊂ hollow triangle ⊂ triangle` is the single bar
`[x₁, x₂)`. -/
example : barcode triFiltration xs 2 1 =
    {⟨1, xs 1, (xs 2 : WithTop ℝ), WithTop.coe_lt_coe.2 (xs_strictMono (by norm_num))⟩} := by
  have hI : Finset.Ioc 0 2 = {1, 2} := by decide
  have hJ1 : Finset.Ioc 1 (2 + 1) = {2, 3} := by decide
  have hJ2 : Finset.Ioc 2 (2 + 1) = {3} := by decide
  have h12 : xs 1 < xs 2 := xs_strictMono (by norm_num)
  simp [barcode, hI, hJ1, hJ2, barMultiplicity_tri_12, barMultiplicity_tri_13,
    barMultiplicity_tri_23, h12]

/-- The loop is alive at `x₁` but no longer at `x₂`. -/
example : barcodeRank (barcode triFiltration xs 2 1) 1 (xs 1) (xs 1) = 1 := by
  rw [barcodeRank_barcode triFiltration_mono rfl xs_strictMono (le_refl 1) (by norm_num) 1]
  exact finrank_tri_11

example : barcodeRank (barcode triFiltration xs 2 1) 1 (xs 1) (xs 2) = 0 := by
  rw [barcodeRank_barcode triFiltration_mono rfl xs_strictMono (by norm_num) (le_refl 2) 1]
  exact finrank_tri_12

/-- `β₁` of the hollow triangle is `1` and that of the triangle is `0`. -/
example : betti hollow 1 = 1 := by
  rw [betti, cycles_hollow, boundaries_hollow, finrank_span_z, finrank_bot]

example : betti (⊤ : PreAbstractSimplicialComplex (Fin 3)) 1 = 0 := by
  rw [betti, cycles_top, boundaries_top, Nat.sub_self]

end MathlibExtTest.Topology.TDA.SimplicialPersistence
