/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Bases
import Mathlib.Tactic

/-! # Alexandroff duplicates and marked lifts -/

public section

open Set Filter Function Topology TopologicalSpace

namespace AlexandroffDuplicate

local notation "lo(" X ")" => (Sum.inl : X → X ⊕ X)
local notation "hi(" X ")" => (Sum.inr : X → X ⊕ X)
local notation "proj(" X ")" => (Sum.elim id id : X ⊕ X → X)

/-- **The topology of the Alexandroff duplicate.**

In the duplicate of a $T_1$ space $X$, use the first copy of $X$ as the lower sheet and the
second copy as the upper sheet. Upper points are isolated. At the lower point over $x$, take
both copies of a neighborhood of $x$, removing only the upper twin of $x$. More generally,
the definition permits any base: the lower trace of an open set is open, and its upper trace
is a punctured neighborhood of every point of the lower trace.

Source: The classical Alexandroff duplicate. S. García-Ferreira and C. Yescas-Aparicio,
[*r-Skeletons on the Alexandroff Duplicate*](https://arxiv.org/pdf/1804.01549v1), §1,
paragraph preceding Theorem 1.4, describes these neighborhoods for Hausdorff spaces. -/
@[expose, instance_reducible]
def topology (X : Type*) [TopologicalSpace X] : TopologicalSpace (X ⊕ X) where
  IsOpen U := IsOpen (lo(X) ⁻¹' U) ∧ ∀ x, lo(X) x ∈ U → hi(X) ⁻¹' U ∈ 𝓝[≠] x
  isOpen_univ := ⟨isOpen_univ, fun _ _ ↦ univ_mem⟩
  isOpen_inter U V hu hv := ⟨hu.1.inter hv.1, fun x hx ↦ inter_mem (hu.2 x hx.1) (hv.2 x hx.2)⟩
  isOpen_sUnion S hs := by
    constructor
    · rw [preimage_sUnion]; exact isOpen_biUnion fun U hU ↦ (hs U hU).1
    · rintro x ⟨U, hU, hx⟩
      exact mem_of_superset ((hs U hU).2 x hx) (preimage_mono (subset_sUnion_of_mem hU))

attribute [local instance] topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private lemma lower_cont : Continuous lo(X) := continuous_def.mpr fun _ h ↦ h.1

private lemma proj_cont : Continuous proj(X) := by
  apply continuous_def.mpr; intro U hU
  exact ⟨hU, fun x hx ↦ nhdsWithin_le_nhds (hU.mem_nhds hx)⟩

private lemma upper_open (x : X) : IsOpen ({hi(X) x} : Set (X ⊕ X)) := by
  constructor
  · have he : lo(X) ⁻¹' {hi(X) x} = ∅ := by ext z; simp
    rw [he]; exact isOpen_empty
  · simp

private lemma upper_closed [T1Space X] (x : X) : IsClosed ({hi(X) x} : Set (X ⊕ X)) := by
  apply isOpen_compl_iff.mp; constructor
  · have he : lo(X) ⁻¹' {hi(X) x}ᶜ = univ := eq_univ_of_forall fun _ ↦ by simp
    rw [he]; exact isOpen_univ
  · intro y _; have he : hi(X) ⁻¹' {hi(X) x}ᶜ = {x}ᶜ := by ext z; simp
    rw [he]
    by_cases h : x = y
    · subst y; exact self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (isClosed_singleton.isOpen_compl.mem_nhds (Ne.symm h))

private lemma lower_nhds [T1Space X] (x : X) :
    𝓝 (lo(X) x) = map lo(X) (𝓝 x) ⊔ map hi(X) (𝓝[≠] x) := by
  apply le_antisymm
  · intro U hU
    obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp (show lo(X) ⁻¹' U ∈ 𝓝 x from hU.1)
    obtain ⟨W, hWU, hWo, hxW⟩ := mem_nhds_iff.mp <| insert_mem_nhds_iff.mpr
      (show hi(X) ⁻¹' U ∈ 𝓝[≠] x from hU.2)
    apply mem_nhds_iff.mpr
    refine ⟨proj(X) ⁻¹' (V ∩ W) \ {hi(X) x}, ?_, (proj_cont.isOpen_preimage _ (hVo.inter hWo)).sdiff
      (upper_closed x), ⟨⟨hxV,hxW⟩, by simp⟩⟩
    rintro (y | y) ⟨⟨hy,hz⟩,hne⟩
    · exact hVU hy
    · rcases hWU hz with he | hm
      · exact (hne (congrArg Sum.inr he)).elim
      · exact hm
  · apply sup_le lower_cont.continuousAt.tendsto
    apply tendsto_nhds.mpr; intro U hU hx; exact hU.2 x hx

private lemma upper_nhds (x : X) : 𝓝 (hi(X) x) = pure (hi(X) x) :=
  (isOpen_singleton_iff_nhds_eq_pure _).mp (upper_open x)

private lemma proj_closed : IsClosedMap proj(X) := by
  intro F hF; apply isOpen_compl_iff.mp; rw [isOpen_iff_mem_nhds]
  intro x hx
  have hlo : lo(X) x ∈ Fᶜ := fun h ↦ hx ⟨_,h,rfl⟩
  have hhi : hi(X) x ∈ Fᶜ := fun h ↦ hx ⟨_,h,rfl⟩
  have he : hi(X) ⁻¹' Fᶜ ∈ 𝓝 x := by
    simpa only [insert_eq_of_mem (show x ∈ hi(X) ⁻¹' Fᶜ from hhi)] using
      (insert_mem_nhds_iff.mpr (hF.isOpen_compl.2 x hlo))
  filter_upwards [hF.isOpen_compl.1.mem_nhds hlo, he] with y hy hz
  rintro ⟨a | a, ha, rfl⟩
  · exact hy ha
  · exact hz ha

/-- **The projection of an Alexandroff duplicate is proper and two-to-one.**

The projection from the duplicate of $X$ onto $X$ is a proper map. No separation hypothesis
is needed for this statement with the specified topology.
The fiber over each point consists exactly of its lower and upper copies. The lower inclusion
is a closed embedding. If $X$ is Hausdorff, its duplicate is Hausdorff too.

Source: Derived here for the projection and sheets of the classical construction in
S. García-Ferreira and C. Yescas-Aparicio,
[*r-Skeletons on the Alexandroff Duplicate*](https://arxiv.org/pdf/1804.01549v1), §1,
paragraph preceding Theorem 1.4, which identifies the lower sheet with $X$. -/
theorem projection : IsProperMap proj(X) ∧
    (∀ x : X, proj(X) ⁻¹' {x} = {lo(X) x, hi(X) x}) ∧ IsClosedEmbedding lo(X) ∧
    (T2Space X → T2Space (X ⊕ X)) := by
  have hf (x : X) : proj(X) ⁻¹' {x} = {lo(X) x, hi(X) x} := by
    ext z; cases z <;> simp
  refine ⟨isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨proj_cont, proj_closed,
    fun x ↦ hf x ▸ ((finite_singleton _).insert _).isCompact⟩, hf, ?_, ?_⟩
  · refine ⟨IsEmbedding.of_leftInverse (g := lo(X)) (fun _ ↦ rfl) proj_cont lower_cont, ?_⟩
    apply isOpen_compl_iff.mp; constructor <;> simp
  · intro _; constructor; rintro (x | x) (y | y) h
    · obtain ⟨u,v, hu,hv,hxu,hyv,hd⟩ := t2_separation (show x ≠ y from fun he ↦ h (he ▸ rfl))
      exact ⟨_,_,hu.preimage proj_cont,hv.preimage proj_cont,hxu,hyv,hd.preimage _⟩
    · exact ⟨_,_,(upper_closed y).isOpen_compl, upper_open y, h, rfl, disjoint_compl_left⟩
    · exact ⟨_,_,upper_open x, (upper_closed x).isOpen_compl, rfl, h.symm, disjoint_compl_right⟩
    · exact ⟨_,_,upper_open x, (upper_closed x).isOpen_compl, rfl, h.symm, disjoint_compl_right⟩

/-- **A lift between duplicates with prescribed upper-sheet points.**

Given $f:X\to Y$ and a set $A\subseteq X$, send the lower point over $x$ to the lower
copy of $f(x)$. Send the upper point over $x$ to the upper copy of
$f(x)$ if $x\in A$, and to its lower copy otherwise. Both sheets project to $f$.

Source: Defined here for the classical duplicate of S. García-Ferreira and C. Yescas-Aparicio,
[*r-Skeletons on the Alexandroff Duplicate*](https://arxiv.org/pdf/1804.01549v1), §1,
paragraph preceding Theorem 1.4. Their Lemma 4.5 instead fixes marked upper points in place
and sends other points to the lower copy under a retraction. -/
@[expose]
noncomputable def lift {X Y : Type*} (f : X → Y) (A : Set X) : X ⊕ X → Y ⊕ Y := by
  classical
  exact Sum.elim (lo(Y) ∘ f) (fun x ↦ if x ∈ A then hi(Y) (f x) else lo(Y) (f x))

omit [TopologicalSpace X] [TopologicalSpace Y] in
private lemma lift_lo (f : X → Y) (A : Set X) (x : X) : lift f A (lo(X) x) = lo(Y) (f x) := rfl

omit [TopologicalSpace X] [TopologicalSpace Y] in
private lemma lift_hi (f : X → Y) (A : Set X) [DecidablePred (· ∈ A)] (x : X) :
    lift f A (hi(X) x) = if x ∈ A then hi(Y) (f x) else lo(Y) (f x) := by simp [lift]

private lemma codiscrete_lift [T1Space Y] (f : X → Y) (A : Set X) : Continuous (lift f A) ↔
    Continuous f ∧ ∀ y, Aᶜ ∈ codiscreteWithin (f ⁻¹' {y}) := by
  classical
  constructor
  · intro h; refine ⟨proj_cont.comp (h.comp lower_cont), fun y ↦ ?_⟩
    apply eventually_codiscreteWithin_iff_forall_eventually_nhdsNE.mpr
    intro x hx
    have hu := h.isOpen_preimage _ (upper_closed y).isOpen_compl
    filter_upwards [hu.2 x (by simp [lift_lo])] with z hz hzy
    intro hzA; exact hz (by simpa [lift_hi, hzA] using hzy)
  · rintro ⟨hc, hm⟩; apply continuous_def.mpr; intro U hU
    constructor
    · exact hU.1.preimage hc
    · intro x hx
      have hlo := hc.continuousAt.preimage_mem_nhds (hU.1.mem_nhds hx)
      have hhi := hc.continuousAt.preimage_mem_nhds (insert_mem_nhds_iff.mpr (hU.2 (f x) hx))
      have ha := eventually_codiscreteWithin_iff_forall_eventually_nhdsNE.mp (hm (f x)) x rfl
      filter_upwards [nhdsWithin_le_nhds hlo, nhdsWithin_le_nhds hhi, ha] with z hl hr hav
      change lift f A (hi(X) z) ∈ U; rw [lift_hi]; split_ifs with hin
      · rcases hr with e | hy
        · exact (hav e hin).elim
        · exact hy
      · exact hl

private lemma trace_iff (F A : Set X) : Aᶜ ∈ codiscreteWithin F ↔
    IsClosed ((Subtype.val : F → X) ⁻¹' A) ∧ IsDiscrete ((Subtype.val : F → X) ⁻¹' A) := by
  rw [← compl_mem_codiscrete_iff, mem_codiscrete_subtype_iff_mem_codiscreteWithin,
    ← preimage_compl, image_preimage_eq_inter_range, Subtype.range_coe]
  exact ⟨fun h ↦ inter_mem h (self_mem_codiscreteWithin _), fun h ↦ mem_of_superset h
    inter_subset_left⟩

/-- **Fiberwise criterion for continuity of a marked lift of duplicates.**

Let $f:X\to Y$ be a function and $A\subseteq X$. For a $T_1$ target, its marked lift between
the duplicate topologies is continuous if and only if $f$ is continuous and, for every $y$,
the marked points in $f^{-1}(y)$ form a closed and discrete subset of that fiber with its
subspace topology. The two conditions on the trace are both required; merely being discrete
need not suffice. In particular, keeping the entire upper sheet requires discrete fibers.

Source: Derived here using the topology of the classical duplicate in S. García-Ferreira and
C. Yescas-Aparicio, [*r-Skeletons on the Alexandroff Duplicate*](https://arxiv.org/pdf/1804.01549v1),
§1, paragraph preceding Theorem 1.4. -/
theorem continuous_lift_iff [T1Space Y] (f : X → Y) (A : Set X) : Continuous (lift f A) ↔
    Continuous f ∧ ∀ y, let T := (Subtype.val : (f ⁻¹' {y}) → X) ⁻¹' A; IsClosed T ∧ IsDiscrete T :=
  (codiscrete_lift f A).trans <| and_congr_right fun _ ↦ forall_congr' fun _ ↦ trace_iff _ _

/-- **All continuous lifts that preserve the lower sheet.**

A map between duplicates that lies over $f:X\to Y$ and takes lower points to their prescribed
lower images is continuous exactly when $f$ is continuous and there is a unique marking $A$
that produces the map and is closed and discrete on each fiber. For the usual duplicate take
$T_1$ bases; only the target separation hypothesis is needed in the stated topology.

Source: Derived here for the classical construction described by S. García-Ferreira and
C. Yescas-Aparicio, [*r-Skeletons on the Alexandroff Duplicate*](https://arxiv.org/pdf/1804.01549v1),
§1, paragraph preceding Theorem 1.4. -/
theorem over_base_iff [T1Space Y] (f : X → Y) (g : X ⊕ X → Y ⊕ Y)
    (hlo : ∀ x, g (lo(X) x) = lo(Y) (f x)) (hp : ∀ z, proj(Y) (g z) = f (proj(X) z)) :
    Continuous g ↔ Continuous f ∧ ∃! A : Set X, g = lift f A ∧ ∀ y,
      let T := (Subtype.val : (f ⁻¹' {y}) → X) ⁻¹' A; IsClosed T ∧ IsDiscrete T := by
  classical
  let A := {x : X | g (hi(X) x) = hi(Y) (f x)}
  have he : g = lift f A := by
    funext z; cases z with
    | inl x => exact hlo x
    | inr x =>
      have H := hp (hi(X) x)
      rw [lift_hi]; split_ifs with h
      · exact h
      · cases eq : g (hi(X) x) with
        | inl y => rw [eq] at H; exact congrArg Sum.inl H
        | inr y =>
          rw [eq] at H
          exact (h (eq.trans (congrArg Sum.inr H))).elim
  constructor
  · intro hg; obtain ⟨hf, hA⟩ := (continuous_lift_iff f A).mp (he ▸ hg)
    refine ⟨hf, A, ⟨he,hA⟩, ?_⟩
    rintro B ⟨hB,_⟩; ext x; change x ∈ B ↔ g (hi(X) x) = hi(Y) (f x)
    rw [hB, lift_hi]; split_ifs <;> simp_all
  · rintro ⟨hf,B,⟨hB,ht⟩,_⟩; exact hB ▸ (continuous_lift_iff f B).mpr ⟨hf,ht⟩

/-- **A finite-marking test on compact fibers.**

Suppose every fiber of $f:X\to Y$ is compact and $X,Y$ are $T_1$. The lift preserving upper
points exactly on $A$ is continuous if and only if $f$ is continuous and each fiber contains
only finitely many points of $A$. Neither global finiteness of $A$ nor a uniform bound on the
sizes of its traces is assumed.

Source: Derived here for the classical duplicate described by S. García-Ferreira and
C. Yescas-Aparicio, [*r-Skeletons on the Alexandroff Duplicate*](https://arxiv.org/pdf/1804.01549v1),
§1, paragraph preceding Theorem 1.4. -/
theorem compact_fibers_iff [T1Space X] [T1Space Y] (f : X → Y) (A : Set X)
    (hc : ∀ y, IsCompact (f ⁻¹' {y})) : Continuous (lift f A) ↔
    Continuous f ∧ ∀ y, (A ∩ f ⁻¹' {y}).Finite := by
  rw [codiscrete_lift]; apply and_congr_right; intro _; apply forall_congr'; intro y
  rw [(hc y).codiscreteWithin_eq, mem_inf_principal, mem_cofinite]
  have he : {x | x ∈ f ⁻¹' {y} → x ∈ Aᶜ}ᶜ = A ∩ f ⁻¹' {y} := by ext z; simp [and_comm]
  rw [he]

/-- **Countability axioms for an Alexandroff duplicate.**

For a $T_1$ space $X$, its duplicate is first countable exactly when $X$ is first countable.
It is separable exactly when the underlying set of $X$ is countable. It is second countable
exactly when $X$ is both countable and first countable.

Source: Derived here for the classical duplicate of S. García-Ferreira and C. Yescas-Aparicio,
[*r-Skeletons on the Alexandroff Duplicate*](https://arxiv.org/pdf/1804.01549v1), §1,
paragraph preceding Theorem 1.4. O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§16, 16.Q, p. 89, asks for an example distinguishing first and second countability, not these
criteria. -/
theorem countability (X : Type*) [TopologicalSpace X] [T1Space X] :
    (FirstCountableTopology (X ⊕ X) ↔ FirstCountableTopology X) ∧
    (SeparableSpace (X ⊕ X) ↔ Countable X) ∧
    (SecondCountableTopology (X ⊕ X) ↔ Countable X ∧ FirstCountableTopology X) := by
  have fstC : FirstCountableTopology (X ⊕ X) ↔ FirstCountableTopology X := by
    refine ⟨fun _ ↦ (projection (X := X)).2.2.1.isEmbedding.firstCountableTopology, fun _ ↦ ?_⟩
    constructor; rintro (x | x)
    · rw [lower_nhds]; infer_instance
    · rw [upper_nhds]; infer_instance
  have sep : SeparableSpace (X ⊕ X) ↔ Countable X := by
    refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
    obtain ⟨D, hc, hd⟩ := exists_countable_dense (X ⊕ X)
    have hm (x : X) : hi(X) x ∈ D := by
      obtain ⟨_, rfl, hy⟩ := hd.inter_open_nonempty _ (upper_open x) (singleton_nonempty _)
      exact hy
    apply countable_univ_iff.mp
    exact (hc.preimage Sum.inr_injective).mono fun x _ ↦ hm x
  refine ⟨fstC, sep, ⟨fun _ ↦ ⟨sep.mp inferInstance, fstC.mp inferInstance⟩, ?_⟩⟩
  rintro ⟨_, h⟩; let := fstC.mpr h; infer_instance

end AlexandroffDuplicate
