/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Convenient.KSpaceQuotientProduct
import MathlibExt.Topology.Compactness.CompactlyGeneratedProduct
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic

/-! # A strict difference between ordinary and compactly generated products

Glue the limit points of countably many convergent sequences to form a fan. Its product
with Baire space has a set that is closed on compact probes but not closed. This example
and the coordinate witness below are derived here.
-/
open Set Function Filter Topology TopologicalSpace
open scoped OnePoint
noncomputable section

-- The paper's exact hypotheses use compact *subspaces*, not an assumed bound
-- on the size of all the compact probes of both spaces.
example {A B C D : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [TopologicalSpace D] [T2Space A] [CompactlyCoherentSpace A] [T2Space (B × D)]
    [CompactlyCoherentSpace (B × D)] {q : A → B} {r : C → D}
    (hq : IsQuotientMap q) (hr : IsQuotientMap r) : IsQuotientMap (Prod.map q r) :=
  hq.prodMap_of_compactlyGenerated hr

namespace FanBaireTest
private abbrev Arms := Σ _ : ℕ, OnePoint ℕ
private abbrev Baire := ℕ → ℕ
private def Fan := OnePoint (ℕ × ℕ)
private def q : Arms → Fan := fun ⟨n, t⟩ ↦ OnePoint.map (Prod.mk n) t
private local instance fanTop : TopologicalSpace Fan := coinduced q inferInstance
private lemma quotient_q : IsQuotientMap q := by
  refine ⟨⟨rfl⟩, ?_⟩; intro y; cases y with
  | none => exact ⟨⟨0, ∞⟩, rfl⟩
  | some p => exact ⟨⟨p.1, (p.2 : OnePoint ℕ)⟩, rfl⟩
private local instance fanHausdorff : T2Space Fan := by
  let e : Fan → OnePoint (ℕ × ℕ) := fun t ↦ t
  apply T2Space.of_injective_continuous (Y := OnePoint (ℕ × ℕ)) (f := e) (fun _ _ h ↦ h)
  apply quotient_q.continuous_iff.mpr; apply continuous_sigma; intro n
  apply OnePoint.continuous_map continuous_of_discreteTopology
  simp only [coclosedCompact_eq_cocompact, cocompact_eq_cofinite]
  have hi : Injective (Prod.mk n : ℕ → ℕ × ℕ) := fun _ _ he ↦ congrArg Prod.snd he
  exact hi.tendsto_cofinite
private def tip : Fan := (∞ : OnePoint (ℕ × ℕ))
private def label (n k : ℕ) : Fan := OnePoint.some (n, k)
private def obstruction : Set (Fan × Baire) := {p | ∃ n, p.1 = label n (p.2 n)}
private abbrev projection := Prod.map q (id : Baire → Baire)
private lemma closed_upstairs : IsClosed (projection ⁻¹' obstruction) := by
  let e := (Homeomorph.sigmaProdDistrib (X := fun _ : ℕ ↦ OnePoint ℕ) (Y := Baire)).symm
  apply e.isQuotientMap.isClosed_preimage.mp
  apply isClosed_sigma_iff.mpr; intro n
  have eq : (fun v : OnePoint ℕ × Baire ↦ (q ⟨n, v.1⟩, v.2)) ⁻¹' obstruction =
      {v | v.1 = OnePoint.some (v.2 n)} := by
    ext ⟨t, v⟩; cases t with
    | infty =>
      change (∃ j, (none : Option (ℕ × ℕ)) = some (j, v j)) ↔ (none : Option ℕ) = some (v n); simp
    | coe k =>
      change (∃ j, (some (n, k) : Option (ℕ × ℕ)) = some (j, v j)) ↔
        (some k : Option ℕ) = some (v n)
      simp
  change IsClosed ((fun v : OnePoint ℕ × Baire ↦ (q ⟨n, v.1⟩, v.2)) ⁻¹' obstruction)
  rw [eq]; exact isClosed_eq continuous_fst
    (OnePoint.continuous_coe.comp ((continuous_apply n).comp continuous_snd))
private lemma not_closed : ¬IsClosed obstruction := by
  intro hc; have outside : (tip, (0 : Baire)) ∈ obstructionᶜ := by
    rintro ⟨n, hn⟩; exact OnePoint.infty_ne_coe _ hn
  obtain ⟨W, hw, V, hv, hWV⟩ := mem_nhds_prod_iff.mp (hc.isOpen_compl.mem_nhds outside)
  rw [nhds_pi, mem_pi'] at hv
  obtain ⟨s, N, hN, sub⟩ := hv
  obtain ⟨n, hn⟩ := s.exists_notMem
  have c : Continuous (fun t : OnePoint ℕ ↦ q ⟨n, t⟩) :=
    quotient_q.continuous.comp continuous_sigmaMk
  have ev : ∀ᶠ k : ℕ in atTop, label n k ∈ W := (OnePoint.continuous_iff_from_nat _).mp c hw
  obtain ⟨k, hk⟩ := ev.exists
  let v : Baire := update 0 n k
  have hv' : v ∈ V := sub fun i hi ↦ by
    have ne : i ≠ n := by rintro rfl; exact hn hi
    simpa [v, ne] using mem_of_mem_nhds (hN i)
  apply hWV (show (label n k, v) ∈ W ×ˢ V from ⟨hk, hv'⟩)
  exact ⟨n, by simp [v]⟩

-- The two factors are Hausdorff k-spaces but their ordinary product is not. The
-- source product is a k-space. Compact generation of the two factors separately
-- therefore cannot replace compact generation of the target product in Theorem 1.5.
private theorem mismatch : T2Space Fan ∧ CompactlyGeneratedSpace Fan ∧
    CompactlyGeneratedSpace Baire ∧
    ¬CompactlyGeneratedSpace (Fan × Baire) ∧ ¬IsQuotientMap projection ∧
    IsClosed[compactlyGenerated.{0} (Fan × Baire)] obstruction ∧ ¬IsClosed obstruction := by
  have fgen : CompactlyGeneratedSpace Fan :=
    compactlyGeneratedSpace_of_coinduced quotient_q.continuous quotient_q.eq_coinduced
  have : UCompactlyGeneratedSpace.{0} (OnePoint ℕ × Baire) :=
    uCompactlyGeneratedSpace_prod_of_locallyCompact_left
  have e := (Homeomorph.sigmaProdDistrib (X := fun _ : ℕ ↦ OnePoint ℕ) (Y := Baire)).symm
  have src : UCompactlyGeneratedSpace.{0} (Arms × Baire) :=
    uCompactlyGeneratedSpace_of_coinduced e.continuous e.isQuotientMap.eq_coinduced
  have nq : ¬IsQuotientMap projection := fun h ↦ not_closed (h.isClosed_preimage.mp closed_upstairs)
  have hgen := quotient_q.prodMap_iff_compactlyGenerated (IsQuotientMap.id (X := Baire))
  refine ⟨inferInstance, fgen, inferInstance, fun h ↦ nq (hgen.mpr h), nq, ?_, not_closed⟩
  rw [← quotient_q.prodMap_coinduced_eq_k (IsQuotientMap.id (X := Baire)), isClosed_coinduced]
  exact closed_upstairs

-- The very non-k-space above can be the *unchecked source* of a quotient
-- factor. The first map presents Baire space by its compact subspaces.
example : ¬CompactlyGeneratedSpace (Fan × Baire) ∧
    IsQuotientMap (Prod.map (fun z : (K : Compacts Baire) × K ↦ (z.2 : Baire))
      (Prod.snd : Fan × Baire → Baire)) := by
  have : Nonempty Fan := ⟨tip⟩
  have hq := (IsQuotientMap.compactPieces_quotient_iff Baire).mpr inferInstance
  have hr := isOpenMap_snd.isQuotientMap (continuous_snd (X := Fan) (Y := Baire))
    (fun x ↦ ⟨(tip, x), rfl⟩)
  exact ⟨mismatch.2.2.2.1, hq.prodMap_of_compactlyGenerated hr⟩
end FanBaireTest
