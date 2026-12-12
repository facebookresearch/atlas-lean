/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import Mathlib.Topology.Sets.Compacts
import MathlibExt.Topology.Compactness.CompactlyGeneratedProduct
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# When a product of ordinary quotient maps is quotient

E. Michael, *Bi-quotient maps and cartesian products of quotient maps*, Annales de
l'Institut Fourier 18 (1968), no. 2, Theorem 1.5 and §7. Unlike the identity-product
test of Theorem 1.3, this result assumes neither map is bi-quotient and singles out
one source rather than imposing local compactness on the other factor.
-/

public section
open Function Set Topology TopologicalSpace
universe u v
namespace Topology.IsQuotientMap
variable {A B C D E : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [TopologicalSpace D] [TopologicalSpace E] {q : A → B} {r : C → D}

-- First descend over the second quotient on a compact probe of A. Then descend
-- over the first quotient with a fixed compact probe of the target product.
private theorem probe_continuous [UCompactlyGeneratedSpace.{u} A]
    (hq : IsQuotientMap q) (hr : IsQuotientMap r) (g : B × D → E)
    (hg : Continuous (g ∘ Prod.map q r)) (K : CompHaus.{v}) (k : C(K, B × D)) :
    Continuous (g ∘ k) := by
  have along (a : A) : Continuous (fun t : K ↦ g (q a, (k t).2)) := by
    have slice : Continuous (fun d : D ↦ g (q a, d)) := hr.continuous_iff.mpr
      (hg.comp (continuous_const.prodMk continuous_id))
    exact slice.comp k.continuous.snd
  let mix (a : A) : C(K, E) := ⟨_, along a⟩
  have cm : Continuous mix := by
    apply continuous_from_uCompactlyGeneratedSpace; intro L p
    apply ContinuousMap.continuous_of_continuous_uncurry
    have h : Continuous (fun z : L × D ↦ g (q (p z.1), z.2)) := by
      apply hr.continuous_lift_prod_right
      exact hg.comp (p.continuous.prodMap continuous_id)
    exact h.comp (continuous_fst.prodMk (k.continuous.snd.comp continuous_snd))
  have H : Continuous (fun z : B × K ↦ g (z.1, (k z.2).2)) := by
    apply hq.continuous_lift_prod_left
    exact ContinuousMap.continuous_uncurry_of_continuous (⟨mix, cm⟩ : C(A, C(K, E)))
  exact H.comp (k.continuous.fst.prodMk continuous_id)

/-- **Product descent from a single compactly generated source.** Let $q:A\to B$ and
$r:C\to D$ be quotient maps. If $A$ and the ordinary product $B\times D$ are compactly
generated, their coordinatewise product is quotient. No such hypothesis is made on $C$
or on $A\times C$. Compact generation here means testing on maps from compact Hausdorff
spaces; the sizes of the test spaces for $A$ and for $B\times D$ may be different.

Source: E. Michael, [*Bi-quotient maps and cartesian products of quotient
maps*](https://aif.centre-mersenne.org/article/AIF_1968__18_2_287_0.pdf), Theorem 1.5,
p. 289, proof pp. 296–297, for Hausdorff $k$-spaces. The version with compact Hausdorff
probes and without separation assumptions is derived here. -/
theorem prodMap_of_compactlyGenerated [UCompactlyGeneratedSpace.{u} A]
    [UCompactlyGeneratedSpace.{v} (B × D)] (hq : IsQuotientMap q) (hr : IsQuotientMap r) :
    IsQuotientMap (Prod.map q r) := by
  refine ⟨.of_isOpen_preimage_iff_isOpen fun S ↦ ⟨?_, fun ho ↦
    ho.preimage (hq.continuous.prodMap hr.continuous)⟩, hq.surjective.prodMap hr.surjective⟩
  intro h; rw [isOpen_iff_continuous_mem] at h ⊢
  exact continuous_from_uCompactlyGeneratedSpace _ (probe_continuous hq hr _ h)

private lemma gen_image {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
    [UCompactlyGeneratedSpace.{v} S] {g : S → T} (h : IsQuotientMap g) :
    UCompactlyGeneratedSpace.{v} T :=
  uCompactlyGeneratedSpace_of_coinduced h.continuous h.eq_coinduced

private lemma first_gen [UCompactlyGeneratedSpace.{v} (A × C)] [Nonempty C] :
    UCompactlyGeneratedSpace.{v} A := by
  have h : IsQuotientMap (Prod.fst : A × C → A) :=
    isOpenMap_fst.isQuotientMap continuous_fst (fun a ↦ ⟨(a, Classical.arbitrary C), rfl⟩)
  exact gen_image h

/-- **Products of quotient maps over first-countable ranges.** If the first source and
both targets are first-countable, the ordinary product of the two quotient maps is
quotient. The other source need not be first-countable.

Source: E. Michael, [*Bi-quotient maps and cartesian products of quotient
maps*](https://aif.centre-mersenne.org/article/AIF_1968__18_2_287_0.pdf), (7.4), p. 297,
for Hausdorff spaces. Dropping Hausdorffness is derived here. -/
theorem prodMap_of_firstCountable [FirstCountableTopology A] [FirstCountableTopology B]
    [FirstCountableTopology D] (hq : IsQuotientMap q) (hr : IsQuotientMap r) :
    IsQuotientMap (Prod.map q r) := prodMap_of_compactlyGenerated.{0, 0} hq hr

private lemma open_k_iff {P : Type*} [TopologicalSpace P] {S : Set P} :
    IsOpen[compactlyGenerated.{v} P] S ↔ ∀ (K : CompHaus.{v}) (k : C(K, P)), IsOpen (k ⁻¹' S) := by
  simp only [isOpen_coinduced, isOpen_sigma_iff, Sigma.forall]; rfl

/-- **The quotient topology on the product is the compactly generated refinement.**
Suppose $q$ and $r$ are quotient maps and their ordinary source product is compactly
generated. Without assuming anything about the target product, its final topology for
$q\times r$ is precisely the refinement of
its ordinary topology generated by compact Hausdorff probes. The probe size used for
this refinement is the one used for the source product.

Source: This topology identity is derived here from E. Michael, [*Bi-quotient maps and
cartesian products of quotient
maps*](https://aif.centre-mersenne.org/article/AIF_1968__18_2_287_0.pdf),
Theorem 1.5, p. 289, proof on pp. 296–297. -/
theorem prodMap_coinduced_eq_k [UCompactlyGeneratedSpace.{v} (A × C)]
    (hq : IsQuotientMap q) (hr : IsQuotientMap r) :
    coinduced (Prod.map q r) inferInstance = compactlyGenerated.{v} (B × D) := by
  cases isEmpty_or_nonempty C with
  | inl he =>
    have : IsEmpty D := ⟨fun d ↦ he.false (hr.surjective d).choose⟩
    exact Subsingleton.elim ..
  | inr _ =>
    have := first_gen (A := A) (C := C)
    ext S; rw [isOpen_coinduced, open_k_iff]; constructor
    · intro hs K k; rw [isOpen_iff_continuous_mem] at hs ⊢
      exact probe_continuous hq hr (· ∈ S) hs K k
    · intro hs; apply UCompactlyGeneratedSpace.isOpen.{v}; intro K k
      exact hs K ⟨_, (hq.continuous.prodMap hr.continuous).comp k.continuous⟩

/-- **Compact generation detects failure of quotientness for a product.** Suppose that
the ordinary source product $A\times C$ is compactly generated. For quotient maps out of
$A$ and $C$,
the ordinary product map is quotient if and only if the ordinary product of the targets
is compactly generated. On the source product and target product one uses compact
Hausdorff probes of the same size.

Source: Derived here from E. Michael, [*Bi-quotient maps and cartesian products of
quotient maps*](https://aif.centre-mersenne.org/article/AIF_1968__18_2_287_0.pdf),
Theorem 1.5, p. 289, and the quotient argument in §7, p. 297. -/
theorem prodMap_iff_compactlyGenerated [UCompactlyGeneratedSpace.{v} (A × C)]
    (hq : IsQuotientMap q) (hr : IsQuotientMap r) :
    IsQuotientMap (Prod.map q r) ↔ UCompactlyGeneratedSpace.{v} (B × D) :=
  ⟨fun h ↦ gen_image h,
    fun _ ↦ ⟨⟨eq_compactlyGenerated.trans (hq.prodMap_coinduced_eq_k hr).symm⟩,
      hq.surjective.prodMap hr.surjective⟩⟩

/-- **Quotient products with a locally compact second range.** Let $q$ and $r$ be
quotient maps. Suppose the first source and second target are generated by compact
Hausdorff probes of a fixed size. If the second target is locally compact Hausdorff,
their ordinary product is quotient. No countability of the second source is required.

Source: E. Michael, [*Bi-quotient maps and cartesian products of quotient
maps*](https://aif.centre-mersenne.org/article/AIF_1968__18_2_287_0.pdf), (7.3), p. 297.
Michael assumes Hausdorff spaces. The form above, with Hausdorffness only on the
locally compact second target and an explicit probe size, is derived here. -/
theorem prodMap_of_locallyCompact_range [UCompactlyGeneratedSpace.{u} A]
    [UCompactlyGeneratedSpace.{u} D] [LocallyCompactSpace D] [T2Space D]
    (hq : IsQuotientMap q) (hr : IsQuotientMap r) : IsQuotientMap (Prod.map q r) := by
  have : UCompactlyGeneratedSpace.{u} B := gen_image hq
  have : UCompactlyGeneratedSpace.{u} (B × D) :=
    uCompactlyGeneratedSpace_prod_of_locallyCompact_right
  exact hq.prodMap_of_compactlyGenerated hr

private def uncons {n : ℕ} (X : Fin (n + 1) → Type*) [∀ i, TopologicalSpace (X i)] :
    (∀ i, X i) ≃ₜ X 0 × (∀ i : Fin n, X i.succ) where
  toEquiv := (Fin.consEquiv X).symm
  continuous_toFun := (continuous_apply 0).prodMk continuous_id.finTail
  continuous_invFun := continuous_fst.finCons continuous_snd

private theorem fin_product (n : ℕ) {X Y : Fin (n + 1) → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, TopologicalSpace (Y i)] [UCompactlyGeneratedSpace.{v} (∀ i, Y i)]
    {p : ∀ i, X i → Y i} (hp : ∀ i, IsQuotientMap (p i))
    (hX : ∀ i ≠ Fin.last n, UCompactlyGeneratedSpace.{u} (X i)) : IsQuotientMap (Pi.map p) := by
  induction n with
  | zero =>
    let _ : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
    let a := Homeomorph.piUnique X; let b := Homeomorph.piUnique Y
    have h := b.symm.isQuotientMap.comp ((hp default).comp a.isQuotientMap)
    convert h using 1
    funext x i; obtain rfl : i = default := Subsingleton.elim ..; rfl
  | succ n ih =>
    let a := uncons X; let b := uncons Y
    cases isEmpty_or_nonempty (Y 0) with
    | inl he =>
      have : IsEmpty (∀ i, Y i) := ⟨fun z ↦ he.false (z 0)⟩
      exact (show IsOpenMap (Pi.map p) from fun _ _ ↦ isOpen_discrete _).isQuotientMap
        (.piMap fun i ↦ (hp i).continuous) (.piMap fun i ↦ (hp i).surjective)
    | inr hn =>
      have : UCompactlyGeneratedSpace.{u} (X 0) := hX 0 (by simp [Fin.ext_iff])
      have : UCompactlyGeneratedSpace.{v} (Y 0 × (∀ i : Fin (n + 1), Y i.succ)) :=
        gen_image b.isQuotientMap
      have : UCompactlyGeneratedSpace.{v} (∀ i : Fin (n + 1), Y i.succ) :=
        gen_image (isOpenMap_snd.isQuotientMap continuous_snd (fun x ↦ ⟨(hn.some, x), rfl⟩))
      have ht := ih (X := fun i ↦ X i.succ) (Y := fun i ↦ Y i.succ) (fun i ↦ hp i.succ)
        (fun i hi ↦ hX i.succ (fun he ↦ hi (Fin.succ_injective _ he)))
      have h := ((hp 0).prodMap_of_compactlyGenerated ht).comp a.isQuotientMap
      have squares : b ∘ Pi.map p =
          Prod.map (p 0) (Pi.map (fun i : Fin (n + 1) ↦ p i.succ)) ∘ a := rfl
      have hh : IsQuotientMap (b ∘ Pi.map p) := squares.symm ▸ h
      have hf := b.symm.isQuotientMap.comp hh
      simpa only [← Function.comp_assoc, Homeomorph.symm_comp_self, Function.id_comp] using hf

/-- **Finite quotient products with one unrestricted source.** Fix any coordinate $j$
in a finite family of quotient maps. If every source except possibly the $j$th and the
ordinary product of all targets are compactly generated, then the coordinatewise map
is quotient. One need not test any intermediate target product separately. Empty
factors are allowed.

Source: This finite-family consequence is derived here from E. Michael, [*Bi-quotient maps and
cartesian products of quotient
maps*](https://aif.centre-mersenne.org/article/AIF_1968__18_2_287_0.pdf),
Theorem 1.5, p. 289, which treats two factors and Hausdorff $k$-spaces. -/
theorem piMap_of_compactlyGenerated_except {I : Type*} [Finite I] (j : I)
    {X Y : I → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
    [UCompactlyGeneratedSpace.{v} (∀ i, Y i)] {p : ∀ i, X i → Y i}
    (hp : ∀ i, IsQuotientMap (p i)) (hX : ∀ i ≠ j, UCompactlyGeneratedSpace.{u} (X i)) :
    IsQuotientMap (Pi.map p) := by
  classical
  let _ := Fintype.ofFinite I
  have : Nonempty I := ⟨j⟩
  let n := Fintype.card I - 1
  have size : Fintype.card I = n + 1 := by have := Fintype.card_pos (α := I); dsimp [n]; omega
  let e₀ := (Fintype.equivFinOfCardEq size).symm
  let e := e₀.trans (Equiv.swap (e₀ (Fin.last n)) j)
  have last : e (Fin.last n) = j := by simp [e]
  let a := Homeomorph.piCongrLeft (Y := X) e
  let b := Homeomorph.piCongrLeft (Y := Y) e
  have : UCompactlyGeneratedSpace.{v} (∀ i, Y (e i)) := gen_image b.symm.isQuotientMap
  have h := fin_product n (fun i ↦ hp (e i))
    (fun i hi ↦ hX _ fun hj ↦ hi (e.injective (hj.trans last.symm)))
  have ht : IsQuotientMap (b.symm ∘ Pi.map p) := h.comp a.symm.isQuotientMap
  have hf := b.isQuotientMap.comp ht
  simpa only [← Function.comp_assoc, Homeomorph.self_comp_symm, Function.id_comp] using hf

/-- **The quotient presentation by compact subspaces.** Give the disjoint union of all
compact subspaces of a space its sum topology, and map each summand to the original
space by inclusion. This projection is quotient if and only if a set in the original
space is open whenever its restriction to each compact subspace is open.

Source: The disjoint-union construction is used in E. Michael, [*Bi-quotient maps and
cartesian products of quotient
maps*](https://aif.centre-mersenne.org/article/AIF_1968__18_2_287_0.pdf),
Example 8.2, p. 298, for a separable metric range. The general criterion is derived here. -/
theorem compactPieces_quotient_iff (P : Type*) [TopologicalSpace P] :
    IsQuotientMap (fun z : (K : Compacts P) × K ↦ (z.2 : P)) ↔ CompactlyCoherentSpace P := by
  let Q (z : (K : Compacts P) × K) : P := z.2
  have cont : Continuous Q := continuous_sigma fun _ ↦ continuous_subtype_val
  have sur : Surjective Q := fun x ↦ ⟨⟨⟨{x}, isCompact_singleton⟩, ⟨x, rfl⟩⟩, rfl⟩
  constructor
  · intro h; apply CompactlyCoherentSpace.of_isOpen; intro S hs
    exact h.isOpen_preimage.mp (isOpen_sigma_iff.mpr fun K ↦ hs K K.isCompact)
  · intro h; refine ⟨.of_isOpen_preimage_iff_isOpen (fun S ↦ ⟨?_, fun ho ↦ ho.preimage cont⟩), sur⟩
    intro ho; exact CompactlyCoherentSpace.isOpen_iff.mpr fun K hk ↦
      isOpen_sigma_iff.mp ho (⟨K, hk⟩ : Compacts P)

/-- **Compact rectangles detect the refined product topology.** In the product of two
Hausdorff spaces, a set is open for the compactly generated refinement if and only if
its restriction to every rectangle $K\times L$ with both factors compact is open in
the rectangle. The factors themselves need not be compactly generated.

Source: This compact-rectangle test is derived here in connection with E. Michael,
[*Bi-quotient maps and cartesian products of quotient
maps*](https://aif.centre-mersenne.org/article/AIF_1968__18_2_287_0.pdf),
Theorem 1.5, p. 289 and the compact-presentation argument, p. 297. -/
theorem isOpen_k_iff_rectangles {P : Type u} {T : Type v} [TopologicalSpace P] [TopologicalSpace T]
    [T2Space P] [T2Space T] (S : Set (P × T)) :
    IsOpen[compactlyGenerated.{max u v} (P × T)] S ↔ ∀ (K : Compacts P) (L : Compacts T),
      IsOpen ((Prod.map ((↑) : K → P) ((↑) : L → T)) ⁻¹' S) := by
  rw [open_k_iff]; constructor
  · intro h K L
    exact h (CompHaus.of (K × L)) ⟨_, continuous_subtype_val.prodMap continuous_subtype_val⟩
  · intro h K k
    let L : Compacts P := ⟨range (fun t ↦ (k t).1), isCompact_range k.continuous.fst⟩
    let M : Compacts T := ⟨range (fun t ↦ (k t).2), isCompact_range k.continuous.snd⟩
    let l : K → L := fun t ↦ ⟨(k t).1, ⟨t, rfl⟩⟩
    let m : K → M := fun t ↦ ⟨(k t).2, ⟨t, rfl⟩⟩
    have hl : Continuous l := k.continuous.fst.subtype_mk _
    have hm : Continuous m := k.continuous.snd.subtype_mk _
    exact (h L M).preimage (hl.prodMk hm)

end Topology.IsQuotientMap
