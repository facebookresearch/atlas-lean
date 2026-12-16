/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AccessibleSets
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Furstenberg–Weiss correspondence

For a translation-invariant family of finite sets of integers and a positive number of colors,
monochromatic configurations are equivalent to nonempty intersections of iterated preimages
for open covers of nonempty compact metric systems, and for clopen covers of minimal systems.
The reverse implication uses the compact space of colorings avoiding these configurations,
a minimal closed shift-invariant subsystem, and coordinate cylinders.

Source: Oscar Quester, *On Some Properties of Accessible Sets*, INTEGERS 25 (2025), Article A64,
Lemma 1.
-/

namespace MetaMathlibExt

@[expose] public section

private theorem open_returns_of_coloring (𝒜 : Set (Finset ℤ)) (r : ℕ)
    (h : ∀ c : ℤ → Fin r, ∃ i : Fin r, ∃ A ∈ 𝒜, ∀ a ∈ A, c a = i)
    (X : Type) [MetricSpace X] [Nonempty X]
    (T : X ≃ₜ X) (U : Fin r → Set X)
    (hcover : ∀ x, ∃ i, x ∈ U i) :
    ∃ i : Fin r, ∃ A ∈ 𝒜,
      (⋂ a : A, iteratePreimage T (a : ℤ) (U i)).Nonempty := by
  classical
  let x : X := Classical.choice inferInstance
  choose c hc using fun n : ℤ => hcover ((T ^ n) x)
  obtain ⟨i, A, hA, hcolor⟩ := h c
  refine ⟨i, A, hA, x, Set.mem_iInter.mpr fun a => ?_⟩
  change (T ^ (a : ℤ)) x ∈ U i
  simpa only [hcolor a a.property] using hc (a : ℤ)

private def colorShift (r : ℕ) : (ℤ → Fin r) ≃ₜ (ℤ → Fin r) :=
  (Homeomorph.piCongrLeft (Y := fun _ : ℤ => Fin r) (Equiv.addRight (1 : ℤ))).symm

private theorem restricted_shift_power (r : ℕ) (K : Set (ℤ → Fin r))
    (hK : K = colorShift r ⁻¹' K) (a : ℤ) (x : K) (n : ℤ) :
    (((colorShift r).sets hK ^ a) x).val n = x.val (n + a) := by
  induction a using Int.induction_on generalizing x n with
  | zero => simp
  | succ a ih =>
    rw [zpow_add, zpow_one, Homeomorph.mul_apply]
    rw [ih]
    change x.val (n + a + 1) = x.val (n + (a + 1))
    rw [add_assoc]
  | pred a ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Homeomorph.mul_apply]
    rw [ih]
    have hinv := congrArg (fun y : K => y.val (n + -(a : ℤ) - 1))
      (((colorShift r).sets hK).apply_symm_apply x)
    change (((colorShift r).sets hK)⁻¹ x).val (n + -(a : ℤ) - 1 + 1) =
      x.val (n + -(a : ℤ) - 1) at hinv
    simpa only [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] using hinv

private theorem coloring_of_minimal_clopen (𝒜 : Set (Finset ℤ))
    (htrans : ∀ A ∈ 𝒜, ∀ t : ℤ, A.image (fun a => a + t) ∈ 𝒜)
    (r : ℕ) (hr : 1 ≤ r)
    (h : ∀ (X : Type) [MetricSpace X] [CompactSpace X] [Nonempty X]
      (T : X ≃ₜ X), IsMinimalSystem T → ∀ U : Fin r → Set X,
      (∀ i, IsClopen (U i)) → (∀ x, ∃ i, x ∈ U i) →
      ∃ i : Fin r, ∃ A ∈ 𝒜,
        (⋂ a : A, iteratePreimage T (a : ℤ) (U i)).Nonempty) :
    ∀ c : ℤ → Fin r, ∃ i : Fin r, ∃ A ∈ 𝒜, ∀ a ∈ A, c a = i := by
  classical
  intro c
  by_contra hc
  let X := ℤ → Fin r
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let T : X ≃ₜ X := colorShift r
  let P : Set X := {f | ∀ A ∈ 𝒜, ∀ i : Fin r, ¬ ∀ a ∈ A, f a = i}
  have hPc : c ∈ P := by
    intro A hA i hm
    exact hc ⟨i, A, hA, hm⟩
  have hP : IsClosed P := by
    have heq : P = ⋂ A : 𝒜, ⋂ i : Fin r, (⋂ a : A.val, {f : X | f a = i})ᶜ := by
      ext f
      simp only [P, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
      constructor
      · intro hf A i hm
        exact hf A A.property i (fun a ha => hm ⟨a, ha⟩)
      · intro hf A hA i hm
        exact hf ⟨A, hA⟩ i (fun a => hm a a.property)
    rw [heq]
    apply isClosed_iInter
    intro A
    apply isClosed_iInter
    intro i
    apply IsOpen.isClosed_compl
    apply isOpen_iInter_of_finite
    intro a
    have hcont : Continuous (fun f : X => f (a : ℤ)) := continuous_apply _
    exact (isOpen_discrete {i}).preimage hcont
  have shift_closed (f : X) (hf : f ∈ P) (t : ℤ) : (fun n => f (n + t)) ∈ P := by
    intro A hA i hm
    apply hf (A.image (fun a => a + t)) (htrans A hA t) i
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact hm a ha
  have hinv : P = T ⁻¹' P := by
    ext f
    constructor
    · intro hf
      exact shift_closed f hf 1
    · intro hf
      have hback := shift_closed (T f) hf (-1)
      change (fun n => f (n + -1 + 1)) ∈ P at hback
      simpa only [neg_add_cancel_right] using hback
  let family : Set (Set X) := {K | IsClosed K ∧ K.Nonempty ∧ K ⊆ P ∧ K = T ⁻¹' K}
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
    · ext f
      exact forall₂_congr fun L hL => Set.ext_iff.mp (hchain hL).2.2.2 f
  obtain ⟨K, _, hmin⟩ := zorn_superset_nonempty family bounds P
    ⟨hP, ⟨c, hPc⟩, Set.Subset.rfl, hinv⟩
  obtain ⟨hK, hKne, hKP, hKT⟩ := hmin.prop
  let S := T.sets hKT
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let : Nonempty K := hKne.coe_sort
  have hminimal : IsMinimalSystem S := by
    rintro ⟨L, hL, hLne, hproper, hSL⟩
    have hsub : Subtype.val '' L ⊆ K := by
      rintro _ ⟨x, _, rfl⟩
      exact x.property
    have himage : T '' (Subtype.val '' L) = Subtype.val '' L := by
      rw [Set.image_image]
      change (Subtype.val ∘ S) '' L = Subtype.val '' L
      rw [Set.image_comp, hSL]
    have hpre : Subtype.val '' L = T ⁻¹' (Subtype.val '' L) :=
      ((Set.preimage_eq_iff_eq_image T.bijective).mpr himage.symm).symm
    have heq := hmin.eq_of_subset
      ⟨hK.isClosedEmbedding_subtypeVal.isClosedMap _ hL, hLne.image _,
        hsub.trans hKP, hpre⟩ hsub
    apply hproper
    apply Set.eq_univ_of_forall
    intro x
    have hx : x.val ∈ Subtype.val '' L := by rw [heq]; exact x.property
    obtain ⟨y, hy, he⟩ := hx
    exact Subtype.val_injective he ▸ hy
  let U : Fin r → Set K := fun i => {x | x.val 0 = i}
  have hU (i : Fin r) : IsClopen (U i) := by
    have hcont : Continuous (fun x : K => x.val 0) :=
      (continuous_apply 0).comp continuous_subtype_val
    exact ⟨(isClosed_discrete {i}).preimage hcont, (isOpen_discrete {i}).preimage hcont⟩
  obtain ⟨i, A, hA, x, hx⟩ := h K S hminimal U hU (fun x => ⟨x.val 0, rfl⟩)
  apply hKP x.property A hA i
  intro a ha
  have hax := Set.mem_iInter.mp hx ⟨a, ha⟩
  change ((S ^ a) x).val 0 = i at hax
  change (((colorShift r).sets hKT ^ a) x).val 0 = i at hax
  simpa only [restricted_shift_power, zero_add] using hax

/-- **Furstenberg–Weiss correspondence for translation-invariant families.** Let $\mathcal{A}$ be
a collection of finite sets of integers that is closed under translation, that is,
$A + t \in \mathcal{A}$ for all $A \in \mathcal{A}$ and $t \in \mathbb{Z}$, and let $r \ge 1$.
For a homeomorphism $T$ and an integer $a$, write $T^{-a}(U)$ for the preimage of $U$ under the
$a$-th power of $T$. Then the following three conditions are equivalent: (a) for every coloring
of $\mathbb{Z}$ with $r$ colors there are a color $i$ and a set $A \in \mathcal{A}$ all of whose
elements have color $i$; (b) for every nonempty compact metric space $X$, every homeomorphism
$T$ of $X$ and every cover of $X$ by $r$ open sets $U_1, \dots, U_r$, there are $i$ and
$A \in \mathcal{A}$ such that $\bigcap_{a \in A} T^{-a}(U_i)$ is nonempty; (c) the same holds
for every nonempty compact metric space $X$, every minimal homeomorphism $T$ of $X$ and every
cover of $X$ by $r$ clopen sets $U_1, \dots, U_r$.

Source: Oscar Quester, *On Some Properties of Accessible Sets*, INTEGERS 25 (2025), Article A64,
        Lemma 1. -/
public theorem furstenberg_weiss_correspondence
    (𝒜 : Set (Finset ℤ))
    (htrans : ∀ A ∈ 𝒜, ∀ t : ℤ, A.image (fun a => a + t) ∈ 𝒜)
    (r : ℕ) (hr : 1 ≤ r) :
    ((∀ c : ℤ → Fin r, ∃ i : Fin r, ∃ A ∈ 𝒜, ∀ a ∈ A, c a = i) ↔
      (∀ (X : Type) [MetricSpace X] [CompactSpace X] [Nonempty X]
        (T : X ≃ₜ X)
        (U : Fin r → Set X),
        (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
          ∃ i : Fin r, ∃ A ∈ 𝒜,
            (⋂ a : A, iteratePreimage T (a : ℤ) (U i)).Nonempty)) ∧
    ((∀ (X : Type) [MetricSpace X] [CompactSpace X] [Nonempty X]
        (T : X ≃ₜ X)
        (U : Fin r → Set X),
        (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
          ∃ i : Fin r, ∃ A ∈ 𝒜,
            (⋂ a : A, iteratePreimage T (a : ℤ) (U i)).Nonempty) ↔
      (∀ (X : Type) [MetricSpace X] [CompactSpace X] [Nonempty X]
        (T : X ≃ₜ X),
        IsMinimalSystem T → ∀ U : Fin r → Set X,
        (∀ i, IsClopen (U i)) → (∀ x, ∃ i, x ∈ U i) →
          ∃ i : Fin r, ∃ A ∈ 𝒜,
            (⋂ a : A, iteratePreimage T (a : ℤ) (U i)).Nonempty))
    := by
  refine ⟨⟨fun h X _ _ _ T U _ hcover => open_returns_of_coloring 𝒜 r h X T U hcover, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h
    apply coloring_of_minimal_clopen 𝒜 htrans r hr
    intro X _ _ _ T _ U ho hcover
    exact h X T U (fun i => (ho i).isOpen) hcover
  · intro h X _ _ _ T _ U ho hcover
    exact h X T U (fun i => (ho i).isOpen) hcover
  · intro h
    intro X _ _ _ T U _ hcover
    exact open_returns_of_coloring 𝒜 r (coloring_of_minimal_clopen 𝒜 htrans r hr h) X T U hcover

end

end MetaMathlibExt
