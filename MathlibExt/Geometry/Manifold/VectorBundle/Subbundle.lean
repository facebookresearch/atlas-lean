/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Topology.VectorBundle.FiniteDimensional

/-!
# Smooth subbundles and the local frame criterion

Let `V → M` be a `C^n` vector bundle whose model fiber `F` is finite-dimensional over a complete
nontrivially normed field `𝕜`, and let `D x` be a subspace of the fiber `V x` for every `x`.
This file defines when the family `D` is a `C^n` subbundle of rank `m`
(`Bundle.IsContMDiffSubbundle`): near every point there is a `C^n` local frame of `V` of which
`m` members span `D` at every point of the frame domain (an adapted frame). For real smooth
bundles over a smooth manifold, possibly with boundary, this classically characterises the smooth
subbundles: the subsets of the total space that are smooth vector bundles for the restricted
projection and embedded submanifolds (with boundary when `M` has one). That equivalence is not
proved here, and no bundle structure on `D` is constructed.

## Main results

* `Bundle.eventually_linearIndependent_of_continuousAt` and
  `Bundle.isOpen_inter_setOf_linearIndependent`: linear independence of finitely many sections
  that are continuous (in particular `C^n`) is an open condition.
* `Bundle.IsContMDiffSubbundle.finrank_eq`: every fiber of a `C^n` subbundle of rank `m` has
  dimension `m`.
* `Bundle.isContMDiffSubbundle_iff_exists_linearIndependent`: the local frame criterion, `D` is a
  `C^n` subbundle of rank `m` if and only if near every point there are `m` local sections that
  are `C^n` and form a basis of `D` at every point; and
  `Bundle.isContMDiffSubbundle_iff_exists_span`, the same when all fibers of `D` have dimension
  `m`, for sections that only span `D`.
* `Bundle.isContMDiffSubbundle_span_singleton` and `Bundle.isContMDiffSubbundle_span_range`:
  the line spanned by a nowhere-vanishing `C^n` section, and the span of `m` everywhere linearly
  independent `C^n` sections, are `C^n` subbundles.

The ranges of a continuous family of projections on a fixed Banach space form a topological
vector bundle inside a trivial bundle (`TauCeti.rangeVectorBundle`).
That construction gives `D` a bundle structure in the topological setting; here `D` lies in an
arbitrary `C^n` bundle and is described by the adapted-frame predicate only.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Lemma 10.32 (for the adapted-frame notion) and Example 10.33 (a), (b), in
  generalised form.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Bundle Filter Function Module Set Submodule

open scoped Topology Bundle Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {n : ℕ∞ω} {m : ℕ}

namespace Bundle

/-! ### Linear independence of sections is an open condition -/

omit [ChartedSpace H M] in
/-- Let `V` be a vector bundle whose model fiber is finite-dimensional over a complete
nontrivially normed field, and let `σ i` be sections of `V`, indexed by any type, that are
continuous at `p` as maps into the total space. If their values at `p` are linearly independent,
then their values are linearly independent at every point of a neighbourhood of `p`. -/
theorem eventually_linearIndependent_of_continuousAt {κ : Type*} {σ : κ → (x : M) → V x}
    {p : M} (hσ : ∀ i, ContinuousAt (T% (σ i)) p) (hli : LinearIndependent 𝕜 (σ · p)) :
    ∀ᶠ y in 𝓝 p, LinearIndependent 𝕜 (σ · y) := by
  let e := trivializationAt F V p
  have hpe : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  have := VectorBundle.finiteDimensional 𝕜 F V p
  have : Finite κ := hli.finite_of_isNoetherian
  -- The sections read in the trivialisation `e`.
  let g : M → κ → F := fun y i ↦ (e ⟨y, σ i y⟩).2
  have hg : ContinuousAt g p := continuousAt_pi.2 fun i ↦
    ((e.continuousAt (e.mem_source.2 hpe)).comp (hσ i)).snd
  have hgp : LinearIndependent 𝕜 (g p) := by
    have h := hli.map' (e.linearEquivAt 𝕜 p hpe).toLinearMap (e.linearEquivAt 𝕜 p hpe).ker
    simpa [g, comp_def, Trivialization.linearEquivAt_apply] using h
  filter_upwards [hg.eventually hgp.eventually, e.open_baseSet.mem_nhds hpe] with y hy hye
  refine LinearIndependent.of_comp (e.linearEquivAt 𝕜 y hye).toLinearMap ?_
  simpa [g, comp_def, Trivialization.linearEquivAt_apply] using hy

omit [ChartedSpace H M] in
/-- Let `V` be a vector bundle whose model fiber is finite-dimensional over a complete
nontrivially normed field, and let `σ i` be sections of `V` that are continuous on an open set
`U` as maps into the total space. Then the set of points of `U` at which the values `σ i y` are
linearly independent is open. -/
theorem isOpen_inter_setOf_linearIndependent {κ : Type*} {σ : κ → (x : M) → V x} {U : Set M}
    (hU : IsOpen U) (hσ : ∀ i, ContinuousOn (T% (σ i)) U) :
    IsOpen (U ∩ {y | LinearIndependent 𝕜 (σ · y)}) := by
  refine isOpen_iff_mem_nhds.2 fun y ⟨hyU, hy⟩ ↦ ?_
  filter_upwards [hU.mem_nhds hyU, eventually_linearIndependent_of_continuousAt
    (fun i ↦ (hσ i).continuousAt (hU.mem_nhds hyU)) hy] with z hzU hz
  exact ⟨hzU, hz⟩

/-! ### Completing independent sections to a local frame -/

omit [CompleteSpace 𝕜] in
/-- A linearly independent family in `F` is part of a basis of `F` indexed by
`Fin (finrank 𝕜 F)`. -/
private theorem exists_basis_fin_extend {κ : Type*} {w : κ → F} (hw : LinearIndependent 𝕜 w) :
    ∃ (b : Basis (Fin (finrank 𝕜 F)) 𝕜 F) (f : κ ↪ Fin (finrank 𝕜 F)), ∀ i, b (f i) = w i := by
  classical
  let W := Submodule.span 𝕜 (Set.range w)
  obtain ⟨C, hC⟩ := W.exists_isCompl
  let b₀ := ((Basis.span hw).prod (Basis.ofVectorSpace 𝕜 C)).map
    (Submodule.prodEquivOfIsCompl W C hC)
  let eq := b₀.indexEquiv (Module.finBasis 𝕜 F)
  refine ⟨b₀.reindex eq, ⟨eq ∘ Sum.inl, eq.injective.comp Sum.inl_injective⟩, fun i ↦ ?_⟩
  simp [b₀]

/-- Sections that are `C^n` on an open set `U` and linearly independent at `p ∈ U` are members
of a `C^n` local frame on a neighbourhood `W ⊆ U` of `p`. -/
private theorem exists_isLocalFrameOn_extend [ContMDiffVectorBundle n F V I] {κ : Type*}
    {s₀ : κ → (x : M) → V x} {U : Set M} (hU : IsOpen U) (hs₀ : ∀ i, CMDiff[U] n (T% (s₀ i)))
    {p : M} (hp : p ∈ U) (hli : LinearIndependent 𝕜 (s₀ · p)) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧ ∃ (s : Fin (finrank 𝕜 F) → (x : M) → V x)
      (f : κ ↪ Fin (finrank 𝕜 F)), IsLocalFrameOn I F n s W ∧ ∀ i, s (f i) = s₀ i := by
  classical
  let e := trivializationAt F V p
  have hpe : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  let Φ := e.linearEquivAt 𝕜 p hpe
  obtain ⟨b, f, hb⟩ := exists_basis_fin_extend (hli.map' Φ.toLinearMap Φ.ker)
  have ht := e.isLocalFrameOn_localFrame_baseSet I n b
  -- Complete the given sections by the frame of `e` induced by `b`.
  let S : Fin (finrank 𝕜 F) → (x : M) → V x := Function.extend f s₀ (e.localFrame b)
  have hSf (i : κ) : S (f i) = s₀ i := f.injective.extend_apply s₀ _ i
  have hSt {j : Fin (finrank 𝕜 F)} (hj : ¬∃ i, f i = j) : S j = e.localFrame b j :=
    Function.extend_apply' _ _ _ hj
  have hSp (j : Fin (finrank 𝕜 F)) : S j p = Φ.symm (b j) := by
    by_cases hj : ∃ i, f i = j
    · obtain ⟨i, rfl⟩ := hj
      simp [hSf, hb]
    · rw [hSt hj, e.localFrame_apply_of_mem_baseSet b hpe]
      simp [Trivialization.basisAt, Φ]
  let O := U ∩ e.baseSet
  have hO : IsOpen O := hU.inter e.open_baseSet
  have hS (j : Fin (finrank 𝕜 F)) : CMDiff[O] n (T% (S j)) := by
    by_cases hj : ∃ i, f i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [hSf]
      exact (hs₀ i).mono inter_subset_left
    · rw [hSt hj]
      exact (ht.contMDiffOn j).mono inter_subset_right
  have hSli : LinearIndependent 𝕜 (S · p) := by
    simp only [hSp]
    exact b.linearIndependent.map' Φ.symm.toLinearMap Φ.symm.ker
  refine ⟨O ∩ {y | LinearIndependent 𝕜 (S · y)},
    isOpen_inter_setOf_linearIndependent hO fun j ↦ (hS j).continuousOn,
    ⟨⟨hp, hpe⟩, hSli⟩, fun y hy ↦ hy.1.1, S, f, ?_, hSf⟩
  refine
    { linearIndependent := fun hy ↦ hy.2
      generating := fun {y} hy ↦ ?_
      contMDiffOn := fun j ↦ (hS j).mono inter_subset_left }
  have := VectorBundle.finiteDimensional 𝕜 F V y
  refine (hy.2.span_eq_top_of_card_eq_finrank' ?_).ge
  rw [Fintype.card_fin, VectorBundle.finrank_eq 𝕜 F V]

/-! ### Smooth subbundles -/

variable (I F n) in
/-- A family `D` of subspaces `D x` of the fibers of a `C^n` vector bundle `V` is a `C^n`
subbundle of rank `m` if near every point `x` there is an adapted frame: an open neighbourhood
`U` of `x`, a `C^n` local frame `s : Fin (finrank 𝕜 F) → Π y, V y` of `V` on `U` and an injective
map `f : Fin m ↪ Fin (finrank 𝕜 F)` such that `D y` is spanned by the vectors `s (f i) y` for
every `y ∈ U`. Over an empty base every family is a subbundle of every rank.

For real smooth bundles over a smooth manifold, possibly with boundary, this classically
characterises the smooth subbundles: the subsets of the total space that are smooth vector bundles
for the restricted projection and embedded submanifolds (with boundary when `M` has one). That
equivalence is not proved here, and no bundle structure on `D` is constructed. -/
def IsContMDiffSubbundle (D : ∀ x, Submodule 𝕜 (V x)) (m : ℕ) : Prop :=
  ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ (s : Fin (finrank 𝕜 F) → (y : M) → V y)
    (f : Fin m ↪ Fin (finrank 𝕜 F)), IsLocalFrameOn I F n s U ∧
      ∀ y ∈ U, D y = span 𝕜 (range fun i ↦ s (f i) y)

variable {D : ∀ x, Submodule 𝕜 (V x)}

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [VectorBundle 𝕜 F V] in
/-- Every fiber of a `C^n` subbundle of rank `m` has dimension `m`. -/
theorem IsContMDiffSubbundle.finrank_eq (hD : IsContMDiffSubbundle I F n D m) (x : M) :
    finrank 𝕜 (D x) = m := by
  obtain ⟨U, -, hxU, s, f, hs, hD⟩ := hD x
  have hli : LinearIndependent 𝕜 (fun i ↦ s (f i) x) :=
    (hs.linearIndependent hxU).comp f f.injective
  rw [hD x hxU, ← Set.finrank, ← linearIndependent_iff_card_eq_finrank_span.1 hli,
    Fintype.card_fin]

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [VectorBundle 𝕜 F V] in
/-- A `C^n` subbundle of rank `m` is a `C^k` subbundle of rank `m` for every `k ≤ n`. -/
theorem IsContMDiffSubbundle.of_le {k : ℕ∞ω} (hD : IsContMDiffSubbundle I F n D m)
    (hkn : k ≤ n) : IsContMDiffSubbundle I F k D m := by
  intro x
  obtain ⟨U, hU, hxU, s, f, hs, hD⟩ := hD x
  exact ⟨U, hU, hxU, s, f,
    { linearIndependent := hs.linearIndependent
      generating := hs.generating
      contMDiffOn := fun i ↦ (hs.contMDiffOn i).of_le hkn }, hD⟩

/-- The local frame criterion. Let `V` be a `C^n` vector bundle whose model fiber `F` is
finite-dimensional over a complete nontrivially normed field, and let `D x` be a subspace of
`V x` for every `x`. Then `D` is a `C^n` subbundle of rank `m`, in the adapted-frame sense of
`IsContMDiffSubbundle`, if and only if every point `x` has
an open neighbourhood `U` with `m` sections `σ i` of `V` that are `C^n` on `U` and whose values
at every `y ∈ U` are linearly independent and span `D y`. -/
theorem isContMDiffSubbundle_iff_exists_linearIndependent [ContMDiffVectorBundle n F V I] :
    IsContMDiffSubbundle I F n D m ↔ ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ σ : Fin m → (y : M) → V y, (∀ i, CMDiff[U] n (T% (σ i))) ∧
        ∀ y ∈ U, LinearIndependent 𝕜 (σ · y) ∧ span 𝕜 (range (σ · y)) = D y := by
  constructor
  · intro hD x
    obtain ⟨U, hU, hxU, s, f, hs, hD⟩ := hD x
    exact ⟨U, hU, hxU, fun i ↦ s (f i), fun i ↦ hs.contMDiffOn (f i), fun y hy ↦
      ⟨(hs.linearIndependent hy).comp f f.injective, (hD y hy).symm⟩⟩
  · intro h x
    obtain ⟨U, hU, hxU, σ, hσ, hσD⟩ := h x
    obtain ⟨W, hW, hxW, hWU, s, f, hs, hsf⟩ :=
      exists_isLocalFrameOn_extend (I := I) hU hσ hxU (hσD x hxU).1
    refine ⟨W, hW, hxW, s, f, hs, fun y hy ↦ ?_⟩
    rw [← (hσD y (hWU hy)).2]
    simp only [hsf]

/-- The local frame criterion for a family of subspaces of constant dimension. Let `V` be a `C^n`
vector bundle whose model fiber `F` is finite-dimensional over a complete nontrivially normed
field, and let `D x` be a subspace of `V x` of dimension `m` for every `x`. Then `D` is a `C^n`
subbundle of rank `m`, in the adapted-frame sense of `IsContMDiffSubbundle`, if and only if
every point `x` has an open neighbourhood `U` with `m` sections of `V` that are `C^n` on `U` and
whose values at every `y ∈ U` span `D y`. -/
theorem isContMDiffSubbundle_iff_exists_span [ContMDiffVectorBundle n F V I]
    (hD : ∀ x, finrank 𝕜 (D x) = m) :
    IsContMDiffSubbundle I F n D m ↔ ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ σ : Fin m → (y : M) → V y, (∀ i, CMDiff[U] n (T% (σ i))) ∧
        ∀ y ∈ U, span 𝕜 (range (σ · y)) = D y := by
  rw [isContMDiffSubbundle_iff_exists_linearIndependent]
  refine forall_congr' fun x ↦ ?_
  refine exists_congr fun U ↦ and_congr_right' <| and_congr_right' <| exists_congr fun σ ↦
    and_congr_right' <| forall₂_congr fun y _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank, h, hD y]

/-! ### Examples -/

/-- Let `V` be a `C^n` vector bundle whose model fiber is finite-dimensional over a complete
nontrivially normed field, and let `σ i`, for `i : Fin m`, be `C^n` sections of `V` whose values
are linearly independent at every point. Then the spans `span (σ · x)` form a `C^n` subbundle of
rank `m`. -/
theorem isContMDiffSubbundle_span_range [ContMDiffVectorBundle n F V I]
    {σ : Fin m → (x : M) → V x} (hσ : ∀ i, CMDiff n (T% (σ i)))
    (hli : ∀ x, LinearIndependent 𝕜 (σ · x)) :
    IsContMDiffSubbundle I F n (fun x ↦ span 𝕜 (range (σ · x))) m :=
  isContMDiffSubbundle_iff_exists_linearIndependent.2 fun _ ↦
    ⟨univ, isOpen_univ, mem_univ _, σ, fun i ↦ (hσ i).contMDiffOn, fun y _ ↦ ⟨hli y, rfl⟩⟩

/-- Let `V` be a `C^n` vector bundle whose model fiber is finite-dimensional over a complete
nontrivially normed field, and let `σ` be a `C^n` section of `V` that vanishes nowhere. Then the
lines `𝕜 ∙ σ x` spanned by its values form a `C^n` subbundle of rank one. -/
theorem isContMDiffSubbundle_span_singleton [ContMDiffVectorBundle n F V I]
    {σ : (x : M) → V x} (hσ : CMDiff n (T% σ)) (hne : ∀ x, σ x ≠ 0) :
    IsContMDiffSubbundle I F n (fun x ↦ 𝕜 ∙ σ x) 1 := by
  have h := isContMDiffSubbundle_span_range (I := I) (F := F) (σ := fun (_ : Fin 1) ↦ σ)
    (fun _ ↦ hσ) fun x ↦ linearIndependent_unique_iff.2 (hne x)
  simpa [Set.range_const] using h

end Bundle
