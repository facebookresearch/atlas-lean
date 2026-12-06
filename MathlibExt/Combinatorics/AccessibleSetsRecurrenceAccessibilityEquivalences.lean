/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AccessibleSets
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Topological recurrence and accessibility

Equivalences between topological recurrence, diffsequence recurrence, accessibility, and
chromatic intersectivity for sets of positive gaps.

Source: Oscar Quester, *On Some Properties of Accessible Sets*, INTEGERS 25 (2025), Article A64,
Theorem 13.
-/

namespace MetaMathlibExt

@[expose] public section

private theorem recurrence_sequences (D : Set ℕ) (h : IsTopologicalRecurrence D)
    (X : Type) [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X)
    (hT : IsMinimalSystem T) (U : Set X) (ho : IsOpen U) (hne : U.Nonempty)
    (k : ℕ) (hk : 1 ≤ k) : ∃ s : Fin k → ℤ, IsDDiffSequence D s ∧
      (U ∩ ⋂ i : Fin k, iteratePreimage T (s i) U).Nonempty := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  induction n with
  | zero =>
    refine ⟨fun _ => 0, fun i hi => by omega, ?_⟩
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, hx, Set.mem_iInter.mpr fun i => ?_⟩
    change (T ^ (0 : ℤ)) x ∈ U
    simpa using hx
  | succ n ih =>
    obtain ⟨s, hs, hv⟩ := ih (by omega)
    let V := U ∩ ⋂ i : Fin (n + 1), iteratePreimage T (s i) U
    have hVo : IsOpen V := ho.inter (isOpen_iInter_of_finite fun i =>
      ho.preimage (T ^ s i).continuous)
    obtain ⟨d, hd, y, hy⟩ := h.2 X T hT V hVo hv
    have hy₀ : y ∈ V := by
      simpa [iteratePreimage] using Set.mem_iInter.mp hy (0 : Fin 2)
    have hy₁ : (T ^ (d : ℤ)) y ∈ V := by
      simpa [iteratePreimage] using Set.mem_iInter.mp hy (1 : Fin 2)
    refine ⟨Fin.cons (s 0 - d) s, ?_, (T ^ (d : ℤ)) y, hy₁.1, ?_⟩
    · intro i hi
      cases i with
      | zero => exact ⟨d, hd, by simp⟩
      | succ i => exact hs i (by omega)
    · apply Set.mem_iInter.mpr
      refine Fin.forall_fin_succ.mpr ⟨?_, fun i => Set.mem_iInter.mp hy₁.2 i⟩
      change (T ^ (s 0 - d)) ((T ^ (d : ℤ)) y) ∈ U
      rw [← Homeomorph.mul_apply, ← zpow_add, sub_add_cancel]
      exact Set.mem_iInter.mp hy₀.2 0

private theorem recurrence_of_sequences (D : Set ℕ) (hD : D ⊆ Set.Ioi 0)
    (h : ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X),
      IsMinimalSystem T → ∀ U : Set X, IsOpen U → U.Nonempty →
        ∀ k : ℕ, 1 ≤ k → ∃ s : Fin k → ℤ, IsDDiffSequence D s ∧
          (U ∩ ⋂ i : Fin k, iteratePreimage T (s i) U).Nonempty) :
    IsTopologicalRecurrence D := by
  refine ⟨hD, fun X _ _ T hT U ho hne => ?_⟩
  obtain ⟨s, hs, x, _, hx⟩ := h X T hT U ho hne 2 (by decide)
  obtain ⟨d, hd, hgap⟩ := hs 0 (by decide)
  change s 1 - s 0 = d at hgap
  refine ⟨d, hd, (T ^ s 0) x, Set.mem_iInter.mpr ?_⟩
  intro j
  fin_cases j
  · simpa [iteratePreimage] using Set.mem_iInter.mp hx 0
  · simp only [iteratePreimage, Set.mem_preimage, Nat.cast_one, one_mul]
    rw [← Homeomorph.mul_apply, ← zpow_add,
      show (d : ℤ) + s 0 = s 1 by omega]
    exact Set.mem_iInter.mp hx 1

private theorem chromatic_of_accessible (D : Set ℕ) (h : IsAccessible D) :
    IsChromaticallyIntersective D := by
  refine ⟨(h 1 le_rfl).1, fun r hr c => ?_⟩
  obtain ⟨x, hx, hs⟩ := (h r hr).2.2 c 2 (by decide)
  exact ⟨x 1, x 0, hx 1 0, hs 0 (by decide)⟩

private theorem accessible_of_chromatic (D : Set ℕ) (h : IsChromaticallyIntersective D) :
    IsAccessible D := by
  classical
  have sequences (n : ℕ) : ∀ (r : ℕ), 1 ≤ r → ∀ c : ℕ+ → Fin r,
      ∃ x : Fin (n + 1) → ℕ+, IsMonochromatic c x ∧
        IsDDiffSequence D (fun i => ((x i : ℕ) : ℤ)) := by
    induction n with
    | zero =>
      intro r hr c
      exact ⟨fun _ => 1, fun _ _ => rfl, fun i hi => by omega⟩
    | succ n ih =>
      intro r hr c
      by_cases hn : n = 0
      · subst n
        obtain ⟨b, a, hc, d, hd, hgap⟩ := h.2 r hr c
        refine ⟨![a, b], ?_, ?_⟩
        · intro i j
          fin_cases i <;> fin_cases j <;> simp [hc]
        · intro i hi
          have : i = 0 := by omega
          subst i
          exact ⟨d, hd, hgap⟩
      · let good (a : ℕ+) : Prop := ∃ x : Fin (n + 1) → ℕ+,
          x 0 = a ∧ IsMonochromatic c x ∧
            IsDDiffSequence D (fun i => ((x i : ℕ) : ℤ))
        let color (a : ℕ+) : Fin (r * 2) :=
          finProdFinEquiv (c a, if good a then (1 : Fin 2) else 0)
        obtain ⟨x, hx, hs⟩ := ih (r * 2) (by omega) color
        have colors (i j : Fin (n + 1)) :=
          Prod.mk.inj (finProdFinEquiv.injective (hx i j))
        let i₁ : Fin (n + 1) := ⟨1, by omega⟩
        have hg₀ : good (x 0) := ⟨x, rfl, fun i j => (colors i j).1, hs⟩
        have hg₁ : good (x i₁) := by
          have he := (colors 0 i₁).2
          simpa [hg₀] using he.symm
        obtain ⟨y, hy, hmy, hsy⟩ := hg₁
        let z : Fin (n + 2) → ℕ+ := Fin.cons (x 0) y
        refine ⟨z, ?_, ?_⟩
        · have hm (i : Fin (n + 2)) : c (z i) = c (x 0) := by
            refine Fin.cases rfl (fun j => ?_) i
            change c (y j) = c (x 0)
            exact (hmy j 0).trans ((congrArg c hy).trans (colors i₁ 0).1)
          exact fun i j => (hm i).trans (hm j).symm
        · intro i hi
          cases i with
          | zero =>
            obtain ⟨d, hd, hgap⟩ := hs 0 (by omega)
            refine ⟨d, hd, ?_⟩
            change (y 0 : ℤ) - (x 0 : ℤ) = d
            rw [hy]
            exact hgap
          | succ i => exact hsy i (by omega)
  intro r hr
  refine ⟨h.1, hr, fun c k hk => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact sequences n r hr c

private theorem recurrence_of_accessible (D : Set ℕ) (h : IsAccessible D) :
    IsTopologicalRecurrence D := by
  classical
  refine ⟨(h 1 le_rfl).1, fun X _ _ T hT U ho hne => ?_⟩
  let V : Set X := ⋃ n : ℤ, (T ^ n) ⁻¹' U
  have hVo : IsOpen V := isOpen_iUnion fun n => ho.preimage (T ^ n).continuous
  have hcover : Set.univ ⊆ V := by
    intro x _
    by_contra hx
    have hproper : Vᶜ ≠ Set.univ := by
      obtain ⟨u, hu⟩ := hne
      intro heq
      have hnu : u ∈ Vᶜ := heq ▸ Set.mem_univ u
      exact hnu (Set.mem_iUnion.mpr ⟨0, by simpa using hu⟩)
    apply hT ⟨Vᶜ, hVo.isClosed_compl, ⟨x, hx⟩, hproper, ?_⟩
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩ hy
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
      apply hz
      refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
      change (T ^ (n + 1)) z ∈ U
      simpa [zpow_add, Homeomorph.mul_apply] using hn
    · intro hy
      refine ⟨T.symm y, ?_, T.apply_symm_apply y⟩
      intro hz
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
      apply hy
      refine Set.mem_iUnion.mpr ⟨n - 1, ?_⟩
      change (T ^ (n - 1)) y ∈ U
      simpa [zpow_sub, Homeomorph.mul_apply] using hn
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover
    (fun n : ℤ => (T ^ n) ⁻¹' U) (fun n => ho.preimage (T ^ n).continuous) hcover
  obtain ⟨z, hz⟩ := hne
  have pick (a : ℕ+) : ∃ i : I, (T ^ (i.val : ℤ)) ((T ^ (a : ℤ)) z) ∈ U := by
    obtain ⟨i, hi, hu⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ ((T ^ (a : ℤ)) z)))
    exact ⟨⟨i, hi⟩, hu⟩
  choose color hc using pick
  have : Nonempty I := ⟨color 1⟩
  obtain ⟨x, hx, hs⟩ := (h (Fintype.card I) (Fintype.card_pos)).2.2
    (fun a => Fintype.equivFin I (color a)) 2 (by decide)
  have he : color (x 1) = color (x 0) := (Fintype.equivFin I).injective (hx 1 0)
  obtain ⟨d, hd, hgap⟩ := hs 0 (by decide)
  change (x 1 : ℤ) - (x 0 : ℤ) = d at hgap
  let y := (T ^ ((color (x 0)).val : ℤ)) ((T ^ (x 0 : ℤ)) z)
  refine ⟨d, hd, y, Set.mem_iInter.mpr ?_⟩
  intro j
  fin_cases j
  · simpa [iteratePreimage, y] using hc (x 0)
  · simp only [iteratePreimage, Set.mem_preimage, Nat.cast_one, one_mul]
    have hlast := hc (x 1)
    rw [he] at hlast
    change (T ^ (d : ℤ)) ((T ^ ((color (x 0)).val : ℤ)) ((T ^ (x 0 : ℤ)) z)) ∈ U
    rw [← Homeomorph.mul_apply, ← Homeomorph.mul_apply, ← zpow_add, ← zpow_add,
      show (d : ℤ) + (color (x 0)).val + (x 0 : ℤ) =
        (color (x 0)).val + (x 1 : ℤ) by omega, zpow_add, Homeomorph.mul_apply]
    exact hlast

private theorem chromatic_of_recurrence (D : Set ℕ) (h : IsTopologicalRecurrence D) :
    IsChromaticallyIntersective D := by
  classical
  refine ⟨h.1, fun r hr c => ?_⟩
  by_contra hc
  have bad (a b : ℕ+) (d : ℕ) (hd : d ∈ D)
      (hgap : (a : ℤ) - (b : ℤ) = d) : c a ≠ c b :=
    fun he => hc ⟨a, b, he, d, hd, hgap⟩
  let X := ℤ → Fin r
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let T : X ≃ₜ X :=
    { toFun := fun f n => f (n + 1)
      invFun := fun f n => f (n - 1)
      left_inv := fun f => by ext n; simp
      right_inv := fun f => by ext n; simp
      continuous_toFun := continuous_pi fun n => continuous_apply (n + 1)
      continuous_invFun := continuous_pi fun n => continuous_apply (n - 1) }
  let F (a : ℤ × {d : ℕ // d ∈ D}) : Set X :=
    {f | f (a.1 + a.2.val) ≠ f a.1}
  have hF (a : ℤ × {d : ℕ // d ∈ D}) : IsClosed (F a) := by
    have cont : Continuous (fun f : X => (f (a.1 + a.2.val), f a.1)) :=
      (continuous_apply _).prodMk (continuous_apply _)
    exact (isClosed_discrete {p : Fin r × Fin r | p.1 ≠ p.2}).preimage cont
  have finite_ok (u : Finset (ℤ × {d : ℕ // d ∈ D})) :
      (Set.univ ∩ ⋂ a ∈ u, F a).Nonempty := by
    obtain ⟨b, hb⟩ := (u.finite_toSet.image Prod.fst).bddBelow
    let f (n : ℤ) : Fin r := if hp : 0 < n - b + 1 then
      c ⟨(n - b + 1).toNat, Int.pos_iff_toNat_pos.mp hp⟩ else ⟨0, hr⟩
    refine ⟨f, Set.mem_univ _, Set.mem_iInter.mpr fun a =>
      Set.mem_iInter.mpr fun ha => ?_⟩
    have hn : b ≤ a.1 := hb ⟨a, ha, rfl⟩
    have hd : 0 < (a.2.val : ℤ) := by exact_mod_cast h.1 a.2.property
    have hp : 0 < a.1 - b + 1 := by omega
    have hq : 0 < a.1 + a.2.val - b + 1 := by omega
    dsimp only [F, Set.mem_ofPred_eq, f]
    simp only [dite_eq_left hp, dite_eq_left hq]
    apply bad _ _ _ a.2.property
    simp only [PNat.mk_coe, Int.toNat_of_nonneg hp.le, Int.toNat_of_nonneg hq.le]
    omega
  obtain ⟨f, _, hf⟩ := isCompact_univ.inter_iInter_nonempty F hF finite_ok
  let P : Set X := ⋂ a, F a
  have hP : IsClosed P := isClosed_iInter hF
  have hPne : P.Nonempty := ⟨f, hf⟩
  have invariant : T '' P = P := by
    ext g
    constructor
    · rintro ⟨f, hf, rfl⟩
      apply Set.mem_iInter.mpr
      intro a
      have ha := Set.mem_iInter.mp hf (a.1 + 1, a.2)
      change f (a.1 + a.2.val + 1) ≠ f (a.1 + 1)
      change f ((a.1 + 1) + a.2.val) ≠ f (a.1 + 1) at ha
      simpa only [add_right_comm] using ha
    · intro hg
      refine ⟨T.symm g, ?_, T.apply_symm_apply g⟩
      apply Set.mem_iInter.mpr
      intro a
      have ha := Set.mem_iInter.mp hg (a.1 - 1, a.2)
      change g (a.1 + a.2.val - 1) ≠ g (a.1 - 1)
      change g ((a.1 - 1) + a.2.val) ≠ g (a.1 - 1) at ha
      simpa only [sub_add_eq_add_sub] using ha
  let family : Set (Set X) := {K | IsClosed K ∧ K.Nonempty ∧ K ⊆ P ∧ T '' K = K}
  have bounds (chain : Set (Set X)) (hchain : chain ⊆ family)
      (hord : IsChain (· ⊆ ·) chain) (hne : chain.Nonempty) :
      ∃ K ∈ family, ∀ L ∈ chain, K ⊆ L := by
    have : Nonempty chain := hne.coe_sort
    refine ⟨⋂₀ chain, ⟨isClosed_sInter fun L hL => (hchain hL).1, ?_, ?_, ?_⟩,
      fun L hL => Set.sInter_subset_of_mem hL⟩
    · exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        (show IsChain (· ⊇ ·) chain from hord.symm).directedOn (fun L hL => (hchain hL).2.1)
        (fun L hL => (hchain hL).1.isCompact) (fun L hL => (hchain hL).1)
    · obtain ⟨L, hL⟩ := hne
      exact (Set.sInter_subset_of_mem hL).trans (hchain hL).2.2.1
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        apply Set.mem_sInter.mpr
        intro L hL
        rw [← (hchain hL).2.2.2]
        exact ⟨x, Set.mem_sInter.mp hx L hL, rfl⟩
      · intro hy
        refine ⟨T.symm y, Set.mem_sInter.mpr fun L hL => ?_, T.apply_symm_apply y⟩
        have hmem := Set.mem_sInter.mp hy L hL
        rw [← (hchain hL).2.2.2] at hmem
        obtain ⟨x, hx, he⟩ := hmem
        simpa [← he] using hx
  obtain ⟨K, _, hmin⟩ := zorn_superset_nonempty family bounds P
    ⟨hP, hPne, Set.Subset.rfl, invariant⟩
  obtain ⟨hK, hKne, hKP, hTK⟩ := hmin.prop
  have hpre : K = T ⁻¹' K :=
    ((Set.preimage_eq_iff_eq_image T.bijective).mpr hTK.symm).symm
  let R := T.sets hpre
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  have minimal : IsMinimalSystem R := by
    rintro ⟨L, hL, hLne, hproper, hinv⟩
    have himage : T '' (Subtype.val '' L) = Subtype.val '' L := by
      rw [Set.image_image]
      change (Subtype.val ∘ R) '' L = Subtype.val '' L
      rw [Set.image_comp, hinv]
    have hsub : Subtype.val '' L ⊆ K := by
      rintro _ ⟨y, _, rfl⟩
      exact y.property
    have heq := hmin.eq_of_subset
      ⟨hK.isClosedEmbedding_subtypeVal.isClosedMap _ hL, hLne.image _,
        hsub.trans hKP, himage⟩ hsub
    apply hproper
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨y, hy, he⟩ := (show x.val ∈ Subtype.val '' L by rw [heq]; exact x.property)
    exact Subtype.val_injective he ▸ hy
  obtain ⟨z, hz⟩ := hKne
  let U : Set K := {x | x.val 0 = z 0}
  have ho : IsOpen U := by
    have cont : Continuous (fun x : K => x.val 0) :=
      (continuous_apply 0).comp continuous_subtype_val
    exact (isOpen_discrete {z 0}).preimage cont
  obtain ⟨d, hd, x, hx⟩ := h.2 K R minimal U ho ⟨⟨z, hz⟩, rfl⟩
  have hx₀ : x.val 0 = z 0 := by
    simpa [iteratePreimage, U] using Set.mem_iInter.mp hx (0 : Fin 2)
  have hx₁ : ((R ^ d) x).val 0 = z 0 := by
    simpa [iteratePreimage, U] using Set.mem_iInter.mp hx (1 : Fin 2)
  have powers (n : ℕ) (y : K) (m : ℤ) : ((R ^ n) y).val m = y.val (m + n) := by
    induction n generalizing m with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Homeomorph.mul_apply]
      change ((R ^ n) y).val (m + 1) = y.val (m + (n + 1 : ℕ))
      rw [ih]
      simp only [Nat.cast_add, Nat.cast_one]
      rw [show m + 1 + (n : ℤ) = m + ((n : ℤ) + 1) by omega]
  rw [powers] at hx₁
  have forbidden := Set.mem_iInter.mp (hKP x.property) (0, ⟨d, hd⟩)
  exact forbidden (by simpa using hx₁.trans hx₀.symm)

/-- **Topological recurrence, accessibility and chromatic intersectivity.** Let $D$ be a set
of positive integers. Say that $D$ has *diffsequence recurrence* if for every compact metric
space $X$, every minimal homeomorphism $T$ of $X$, every nonempty open set $U \subseteq X$ and
every $k \ge 1$ there are integers $s_1, \dots, s_k$ forming a $D$-diffsequence such that
$U \cap T^{-s_1}U \cap \dots \cap T^{-s_k}U$ is nonempty, where $T^{-s}U$ is the preimage of $U$
under the integer power $T^s$. Then the following are equivalent: $D$ is a set of topological
recurrence; $D$ has diffsequence recurrence; $D$ is accessible; $D$ is chromatically
intersective.

Source: Oscar Quester, *On Some Properties of Accessible Sets*, INTEGERS 25 (2025), Article A64,
        Theorem 13. -/
public theorem recurrence_accessibility_equivalences (D : Set ℕ)
    (hD : D ⊆ Set.Ioi 0) :
    (IsTopologicalRecurrence D ↔
      ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X),
        IsMinimalSystem T → ∀ U : Set X, IsOpen U → U.Nonempty →
          ∀ k : ℕ, 1 ≤ k → ∃ s : Fin k → ℤ,
            IsDDiffSequence D s ∧
              (U ∩ ⋂ i : Fin k, iteratePreimage T (s i) U).Nonempty) ∧
    ((∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X ≃ₜ X),
        IsMinimalSystem T → ∀ U : Set X, IsOpen U → U.Nonempty →
          ∀ k : ℕ, 1 ≤ k → ∃ s : Fin k → ℤ,
            IsDDiffSequence D s ∧
              (U ∩ ⋂ i : Fin k, iteratePreimage T (s i) U).Nonempty) ↔
      IsAccessible D) ∧
    (IsAccessible D ↔ IsChromaticallyIntersective D)
    := by
  refine ⟨⟨recurrence_sequences D, recurrence_of_sequences D hD⟩,
    ⟨?_, ?_⟩, ⟨chromatic_of_accessible D, accessible_of_chromatic D⟩⟩
  · intro hs
    exact accessible_of_chromatic D
      (chromatic_of_recurrence D (recurrence_of_sequences D hD hs))
  · intro ha
    exact recurrence_sequences D (recurrence_of_accessible D ha)

end

end MetaMathlibExt
