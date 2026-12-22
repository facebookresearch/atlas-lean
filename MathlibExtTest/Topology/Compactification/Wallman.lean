/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Compactification.Wallman
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic

open Set Filter Function Order Topology TopologicalSpace OnePoint OrderDual Wallman

namespace WallmanTest

local notation "I(" X ")" => Order.Ideal (Closeds X)ᵒᵈ
local notation "W(" X ")" =>
  Subtype (fun p : WithLower I(X) ↦ Order.Ideal.IsMaximal (WithLower.ofLower p))
local notation "val(" p ")" => WithLower.ofLower (Subtype.val p)

-- A free Wallman point above the discrete naturals yields a raw trace strictly
-- below the principal point at infinity: all its members contain infinity, but
-- the closed singleton of infinity is missing. Ordinary extension to the compact
-- Hausdorff target is a different test: the Stone–Čech extension exists.
example : let f : C(ℕ, OnePoint ℕ) := ⟨(↑), OnePoint.continuous_coe⟩
    (∃ (p : W(ℕ)) (q : W(OnePoint ℕ)),
      (∀ F : Closeds ℕ, (F : Set ℕ).Finite → p ∉ hull F) ∧
      (∀ G : Closeds (OnePoint ℕ), q ∈ hull G ↔ ∞ ∈ G) ∧
      trace f p < val(q) ∧ ¬ (trace f p).IsMaximal ∧
      toDual ({∞} : Closeds (OnePoint ℕ)) ∉ trace f p) ∧
    (∃ k : C(StoneCech ℕ, OnePoint ℕ), ∀ n, k (stoneCechUnit n) = f n) := by
  let f : C(ℕ, OnePoint ℕ) := ⟨(↑), OnePoint.continuous_coe⟩
  refine ⟨?_, ⟨⟨stoneCechExtend f.continuous, continuous_stoneCechExtend _⟩,
    fun n ↦ stoneCechExtend_stoneCechUnit f.continuous n⟩⟩
  obtain ⟨e, _, _, mark, _⟩ := marking ℕ
  let := (compact_t1 ℕ).1; let u := Filter.hyperfilter ℕ; let p := (u.map e).lim
  have lim : Tendsto e (u : Filter ℕ) (𝓝 p) := (u.map e).le_nhds_lim
  have free (F : Closeds ℕ) (fin : (F : Set ℕ).Finite) : p ∉ hull F := by
    let C : Closeds ℕ := ⟨(F : Set ℕ)ᶜ, isClosed_discrete _⟩
    have m : p ∈ hull C := ((closed_basis ℕ).2.1 C).mem_of_tendsto lim
      (mem_of_superset (fin.compl_mem_hyperfilter : (F : Set ℕ)ᶜ ∈ u) (fun n hn ↦ (mark n C).mpr hn))
    intro h; have both : toDual (C ⊓ F) ∈ val(p) := val(p).sup_mem m h
    rw [show C ⊓ F = ⊥ from SetLike.coe_injective (compl_inter_self (F : Set ℕ))] at both
    exact (Order.Ideal.isProper_iff_top_notMem.mp p.prop.toIsProper) both
  obtain ⟨entry, _, _, qm, _⟩ := marking (OnePoint ℕ); let q := entry ∞
  have le : trace f p ≤ val(q) := by
    intro i m; apply (qm ∞ (ofDual i)).mpr; by_contra no
    have small := ((OnePoint.isClosed_iff_of_notMem no).mp (ofDual i).isClosed).2.finite_of_discrete
    exact free ((ofDual i).preimage f.continuous) small m
  let sing : Closeds (OnePoint ℕ) := {∞}
  have no : toDual sing ∉ trace f p := by
    apply free (sing.preimage f.continuous); apply Set.Finite.subset (finite_empty)
    exact fun n h ↦ (OnePoint.coe_ne_infty n h).elim
  have lt : trace f p < val(q) := le.lt_of_not_ge (fun bad ↦ no (bad ((qm ∞ sing).mpr rfl)))
  exact ⟨p, q, free, qm ∞, lt, fun h ↦ q.prop.toIsProper.ne_univ (h.maximal_proper lt), no⟩

-- Even on the Wallman space itself the finite-label inclusion extends: send every
-- nonprincipal point to infinity. This is not the raw-trace map ruled out above.
example : ∃ (e : ℕ → W(ℕ)) (k : C(W(ℕ), OnePoint ℕ)), IsEmbedding e ∧ DenseRange e ∧
    (∀ n, k (e n) = n) ∧ ∀ p ∉ range e, k p = ∞ := by
  classical
  obtain ⟨e, emb, dense, _, _⟩ := marking ℕ
  let := (compact_t1 ℕ).2
  have singletonOpen (n : ℕ) : IsOpen ({e n} : Set W(ℕ)) := by
    obtain ⟨U, op, pre⟩ := emb.isInducing.isOpen_iff.mp (isOpen_discrete ({n} : Set ℕ))
    have narrow := dense.subset_closure_image_preimage_of_isOpen op
    rw [pre, image_singleton, isClosed_singleton.closure_eq] at narrow
    have self : e n ∈ U := (show n ∈ e ⁻¹' U by rw [pre]; exact mem_singleton _)
    exact narrow.antisymm (singleton_subset_iff.mpr self) ▸ op
  let k (p : W(ℕ)) : OnePoint ℕ := if h : p ∈ range e then ↑h.choose else ∞
  have finiteLabel (n : ℕ) : k (e n) = ↑n := by
    dsimp only [k]; rw [dite_eq_left (mem_range_self n)]; exact congrArg OnePoint.some
      (emb.injective (mem_range_self (f := e) n).choose_spec)
  have missing (p) (h : p ∉ range e) : k p = ∞ := dite_eq_right h
  have pre {S : Set (OnePoint ℕ)} (no : ∞ ∉ S) : k ⁻¹' S = e '' (((↑) : ℕ → OnePoint ℕ) ⁻¹' S) := by
    ext p; constructor
    · intro hit; by_cases h : p ∈ range e
      · obtain ⟨n,rfl⟩ := h; exact ⟨n,(show (n : OnePoint ℕ) ∈ S by rw [← finiteLabel n]; exact hit),rfl⟩
      · exact (no (missing p h ▸ hit)).elim
    · rintro ⟨n, hn, rfl⟩; change k (e n) ∈ S; rwa [finiteLabel]
  have cont : Continuous k := by
    constructor; intro S op; by_cases h : ∞ ∈ S
    · apply isClosed_compl_iff.mp; rw [← preimage_compl, pre (show ∞ ∉ Sᶜ from fun z ↦ z h)]
      exact (((OnePoint.isOpen_iff_of_mem h).mp op).2.finite_of_discrete.image e).isClosed
    · rw [pre h]; apply isOpen_iff_mem_nhds.mpr; rintro _ ⟨n, hn, rfl⟩
      exact mem_of_superset ((singletonOpen n).mem_nhds (mem_singleton _))
        (singleton_subset_iff.mpr ⟨n, hn, rfl⟩)
  exact ⟨e, ⟨k, cont⟩, emb, dense, finiteLabel, missing⟩

-- Each closed subspace is realized by its full hull, with no normality or T₁ assumption. This
-- checks exact image as well as injectivity, including for the empty closed set.
example {X : Type*} [TopologicalSpace X] (F : Closeds X) :
    ∃ e : W(F) ≃ₜ hull F, ∀ p, val((e p).val) = trace (⟨Subtype.val,continuous_subtype_val⟩ : C(F, X)) p := by
  let f : C(F, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have cf : IsClosedMap f := F.isClosed.isClosedMap_subtype_val
  obtain ⟨g, mark, im⟩ := map_hulls f cf
  have inj : Injective g := by
    intro p q eq; apply Subtype.ext; apply WithLower.ofLower.injective
    apply SetLike.ext; intro i
    let C := ofDual i
    let G : Closeds X := ⟨f '' (C : Set F), cf _ C.isClosed⟩
    have pull : G.preimage f.continuous = C := SetLike.coe_injective (preimage_image_eq _ Subtype.val_injective)
    have ev : val(g p) = val(g q) := congrArg (fun z : W(X) ↦ val(z)) eq
    rw [mark, mark] at ev
    have iff := Iff.of_eq (congrArg (fun J : I(X) ↦ toDual G ∈ J) ev)
    change (toDual (G.preimage f.continuous) ∈ val(p)) ↔ (toDual (G.preimage f.continuous) ∈ val(q)) at iff
    rw [pull] at iff; exact iff
  have top : hull (⊤ : Closeds F) = univ := eq_univ_of_forall fun p ↦ val(p).bot_mem
  have whole := im ⊤; rw [top, image_univ] at whole
  have full : (⟨f '' ((⊤ : Closeds F) : Set F),cf _ (⊤ : Closeds F).isClosed⟩ : Closeds X) = F := by
    apply SetLike.coe_injective; exact (image_univ.trans Subtype.range_val)
  rw [full] at whole
  have ind : IsInducing g := by
    refine ⟨le_antisymm g.continuous.le_induced ?_⟩
    apply le_trans _ (closed_basis F).1.eq_generateFrom.symm.le
    apply le_generateFrom; rintro _ ⟨C, rfl⟩
    let G : Closeds X := ⟨f '' (C : Set F), cf _ C.isClosed⟩
    have pre : G.preimage f.continuous = C := SetLike.coe_injective
      (preimage_image_eq _ Subtype.val_injective)
    refine isOpen_induced_iff.mpr ⟨(hull G)ᶜ, ((closed_basis X).2.1 G).isOpen_compl, ?_⟩
    ext p; apply not_congr; change toDual G ∈ val(g p) ↔ _
    rw [mark]; change toDual (G.preimage f.continuous) ∈ val(p) ↔ _; rw [pre]; rfl
  have emb : IsEmbedding g := ⟨ind, inj⟩
  exact ⟨emb.toHomeomorph.trans (Homeomorph.setCongr whole), mark⟩

-- Hausdorffness is not automatic: this native compact T₁ space is not Hausdorff.
-- If its Wallman space were Hausdorff, so would its embedded copy be.
example : ¬ T2Space W(CofiniteTopology ℕ) ∧ CompactSpace W(CofiniteTopology ℕ) := by
  refine ⟨fun h ↦ ?_, (compact_t1 _).1⟩
  obtain ⟨e, emb, _, _, _⟩ := marking (CofiniteTopology ℕ)
  let : Infinite (CofiniteTopology ℕ) := Infinite.of_injective CofiniteTopology.of CofiniteTopology.of.injective
  have ht := emb.t2Space
  have sep := t2_separation (show CofiniteTopology.of (0:ℕ) ≠ CofiniteTopology.of 1 from
    fun eq ↦ zero_ne_one (CofiniteTopology.of.injective eq))
  obtain ⟨U, V, ou, ov, hu, hv, d⟩ := sep
  have fu := CofiniteTopology.isOpen_iff.mp ou ⟨_, hu⟩
  have fv := CofiniteTopology.isOpen_iff.mp ov ⟨_, hv⟩
  have both := fu.union fv
  rw [← compl_inter, d.inter_eq] at both; exact infinite_univ (by simpa using both)

-- A continuous closed map with an infinite noncompact fiber still has maximal
-- raw traces. Closedness, not properness, is the condition in `closed_iff`.
example : let f : C(ℕ, Unit) := ContinuousMap.const _ ()
    (∀ p : W(ℕ), (trace f p).IsMaximal) ∧ ¬ IsCompact (f ⁻¹' {()}) := by
  let f : C(ℕ, Unit) := ContinuousMap.const _ ()
  refine ⟨(closed_iff f).mp (fun _ _ ↦ isClosed_discrete _), ?_⟩
  intro comp; have eq : f ⁻¹' {()} = univ := eq_univ_of_forall (fun _ ↦ rfl)
  exact infinite_univ (eq ▸ comp.finite_of_discrete)

end WallmanTest
