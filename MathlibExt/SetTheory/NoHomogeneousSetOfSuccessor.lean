/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.SetTheory.InfinitaryCombinatorics.PartitionRelation
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Image
import Mathlib.Logic.Function.Basic
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.WellFounded
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Defs
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.ToNat
import Mathlib.SetTheory.Ordinal.Basic

/-!
# No homogeneous set of successor cardinality

For every infinite cardinal `κ`, the two-element subsets of `2 ^ κ` have a two-colouring
with no homogeneous set of cardinality `Order.succ κ`, and hence so do the two-element
subsets of `Order.succ κ` itself. The colouring compares the two functions at the first
argument where they differ; a homogeneous set of size `κ⁺` would give a strictly monotone
`κ⁺`-sequence in the lexicographic order, which is ruled out by a descent on ordinals.

## References

* J. D. Monk, *Notes on Set Theory*, University of Colorado Boulder, July 22, 2024,
  Chapter 24, Theorem 24.5 (using Theorem 21.5) and Corollary 24.6,
  http://euclid.colorado.edu/~monkd/full.pdf.
-/

@[expose] public section

open Cardinal

namespace MathlibExt.SetTheory.InfinitaryCombinatoricsWanted

universe u

/-- A set of cardinality two is an unordered pair. -/
private theorem exists_ne_pair {X : Type u} {s : Set X} (hs : #s = 2) :
    ∃ x y, x ≠ y ∧ s = {x, y} := by
  have hs' : s.ncard = 2 := by
    simpa only [Cardinal.toNat_mk, Nat.card_coe_set_eq, Cardinal.toNat_ofNat] using
      congrArg Cardinal.toNat hs
  exact Set.ncard_eq_two.mp hs'

/-- A two-element set has cardinality two. -/
private theorem mk_ne_pair {X : Type u} {x y : X} (hne : x ≠ y) :
    #({x, y} : Set X) = 2 := by
  rw [Cardinal.mk_insert (by simpa using hne), Cardinal.mk_singleton,
    one_add_one_eq_two]

/-- First argument where two Boolean-valued functions on an ordinal differ. -/
private noncomputable def firstDiff {o : Ordinal.{u}} (f g : o.ToType → Bool)
    (h : ∃ x, f x ≠ g x) : o.ToType :=
  WellFoundedLT.min {x | f x ≠ g x} h

/-- The functions differ at their first difference. -/
private theorem firstDiff_ne {o : Ordinal.{u}} {f g : o.ToType → Bool}
    {h : ∃ x, f x ≠ g x} : f (firstDiff f g h) ≠ g (firstDiff f g h) :=
  WellFounded.min_mem wellFounded_lt {x | f x ≠ g x} h

/-- The first difference is below any point where the functions differ. -/
private theorem firstDiff_le {o : Ordinal.{u}} {f g : o.ToType → Bool}
    {h : ∃ x, f x ≠ g x} {x : o.ToType} (hx : f x ≠ g x) :
    firstDiff f g h ≤ x :=
  WellFoundedLT.min_le hx

/-- The functions agree strictly below their first difference. -/
private theorem firstDiff_eq_of_lt {o : Ordinal.{u}} {f g : o.ToType → Bool}
    {h : ∃ x, f x ≠ g x} {x : o.ToType} (hx : x < firstDiff f g h) :
    f x = g x := by
  by_contra hne
  exact not_le_of_gt hx (firstDiff_le hne)

/-- The first difference does not depend on the order of the functions. -/
private theorem firstDiff_symm {o : Ordinal.{u}} {f g : o.ToType → Bool}
    {h : ∃ x, f x ≠ g x} {h' : ∃ x, g x ≠ f x} :
    firstDiff f g h = firstDiff g f h' := by
  have h1 : f (firstDiff g f h') ≠ g (firstDiff g f h') :=
    Ne.symm (firstDiff_ne (f := g) (g := f) (h := h'))
  have h2 : g (firstDiff f g h) ≠ f (firstDiff f g h) :=
    Ne.symm (firstDiff_ne (f := f) (g := g) (h := h))
  exact le_antisymm (firstDiff_le h1) (firstDiff_le h2)

/-- Lexicographic strict order: `f` is below `g` when they first differ with `f` false
and `g` true. -/
private def lexLt {o : Ordinal.{u}} (f g : o.ToType → Bool) : Prop :=
  ∃ Δ : o.ToType, (∀ x : o.ToType, x < Δ → f x = g x) ∧ f Δ = false ∧ g Δ = true

/-- Lexicographically ordered functions are distinct. -/
private theorem lexLt_ne {o : Ordinal.{u}} {f g : o.ToType → Bool} (h : lexLt f g) :
    f ≠ g := by
  obtain ⟨Δ, _, hf, hg⟩ := h
  intro heq
  rw [heq] at hf
  rw [hf] at hg
  exact Bool.false_ne_true hg

/-- Lexicographically ordered functions differ somewhere. -/
private theorem lexLt_exists {o : Ordinal.{u}} {f g : o.ToType → Bool} (h : lexLt f g) :
    ∃ x, f x ≠ g x := by
  obtain ⟨Δ, _, hf, hg⟩ := h
  exact ⟨Δ, by rw [hf, hg]; exact Bool.false_ne_true⟩

/-- At the first difference of lexicographically ordered functions, the values are
`false` and `true`. -/
private theorem lexLt_firstDiff_values {o : Ordinal.{u}} {f g : o.ToType → Bool}
    (h : lexLt f g) :
    f (firstDiff f g (lexLt_exists h)) = false ∧
      g (firstDiff f g (lexLt_exists h)) = true := by
  have hcopy := h
  obtain ⟨Δ₀, hagree, hf0, hg0⟩ := hcopy
  have hle : firstDiff f g (lexLt_exists h) ≤ Δ₀ :=
    firstDiff_le (by rw [hf0, hg0]; exact Bool.false_ne_true)
  have hne : f (firstDiff f g (lexLt_exists h)) ≠ g (firstDiff f g (lexLt_exists h)) :=
    firstDiff_ne
  have hff : f (firstDiff f g (lexLt_exists h)) = false := by
    by_contra hcon
    have hft : f (firstDiff f g (lexLt_exists h)) = true := Bool.eq_true_of_ne_false hcon
    have hgf : g (firstDiff f g (lexLt_exists h)) = false :=
      Bool.eq_false_of_ne_true (fun hh ↦ hne (hft.trans hh.symm))
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rw [hft] at hf0
      exact Bool.false_ne_true hf0.symm
    · have hcon2 := hagree _ hlt
      rw [hft, hgf] at hcon2
      exact Bool.false_ne_true hcon2.symm
  exact ⟨hff, Bool.eq_true_of_ne_false (fun hh ↦ hne (hff.trans hh.symm))⟩

/-- The order on `Ordinal.ToType` agrees with the order on the underlying ordinals. -/
private theorem toType_lt_iff {μ : Ordinal.{u}} {x y : μ.ToType} :
    x < y ↔ (x : Ordinal) < (y : Ordinal) := by
  constructor
  · intro h
    have h' : x.toOrd < y.toOrd := (Ordinal.ToType.mk.symm.lt_iff_lt).mpr h
    exact h'
  · intro h
    have h' : x.toOrd < y.toOrd := h
    exact (Ordinal.ToType.mk.symm.lt_iff_lt).mp h'

/-- The coercion from initial segments of `Ordinal.ToType` back into the whole type. -/
private noncomputable def toTypeRes {μ : Ordinal.{u}} (δ : μ.ToType) :
    ((δ : Ordinal)).ToType → μ.ToType :=
  fun y ↦ Ordinal.ToType.mk ⟨(y : Ordinal), Set.mem_Iio.mpr
    (lt_trans (Set.mem_Iio.mp y.toOrd.property) (Set.mem_Iio.mp δ.toOrd.property))⟩

/-- The coercion preserves the underlying ordinals. -/
private theorem toTypeRes_ord {μ : Ordinal.{u}} (δ : μ.ToType)
    (y : ((δ : Ordinal)).ToType) :
    ((toTypeRes δ y : μ.ToType) : Ordinal) = (y : Ordinal) := by
  simp only [toTypeRes, Ordinal.ToType.toOrd, OrderIso.symm_apply_apply]

/-- Every well-order of size at least `κ⁺` has a subset of size at least `κ⁺` in which
every element has a strictly larger element. -/
private theorem exists_nomax_subset (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ)
    (T : Type u) [LinearOrder T] (wfT : WellFounded ((· < ·) : T → T → Prop))
    (hT : Order.succ κ ≤ #T) :
    ∃ S : Set T, Order.succ κ ≤ #↥S ∧ ∀ t : ↥S, ∃ u : ↥S, t < u := by
  set Sstar : Set T := {t | {u | t < u}.Infinite} with hSstar
  have hFfin : Sstarᶜ.Finite := by
    by_contra hcon
    have hinf : Sstarᶜ.Infinite := hcon
    have hne : Sstarᶜ.Nonempty := hinf.nonempty
    set m := wfT.min Sstarᶜ hne with hm
    have hmF : m ∈ Sstarᶜ := WellFounded.min_mem wfT Sstarᶜ hne
    have hmin : ∀ u ∈ Sstarᶜ, m ≤ u := fun u hu ↦ not_lt.mp (wfT.not_lt_min Sstarᶜ hu)
    have hsdiff : (Sstarᶜ \ {m}).Infinite := hinf.sdiff (Set.finite_singleton m)
    have hsup : (Sstarᶜ \ {m}) ⊆ {u | m < u} := by
      intro u hu
      simp only [Set.mem_sdiff, Set.mem_singleton_iff] at hu
      obtain ⟨huF, hne'⟩ := hu
      exact lt_of_le_of_ne (hmin u huF) (Ne.symm hne')
    have hinf2 : {u | m < u}.Infinite := Set.Infinite.mono hsup hsdiff
    have hmS : m ∈ Sstar := hinf2
    exact hmF hmS
  have hcard : #T ≤ #↥Sstar + #↥(Sstarᶜ) := by
    have hunion : (Set.univ : Set T) = Sstar ∪ Sstarᶜ := (Set.union_compl_self Sstar).symm
    have hle := Cardinal.mk_union_le Sstar Sstarᶜ
    rw [← hunion, Cardinal.mk_univ] at hle
    exact hle
  have hle : Order.succ κ ≤ #↥Sstar := by
    by_contra hcon
    rw [not_le] at hcon
    have h1 : #↥Sstar ≤ κ := Order.lt_succ_iff.mp hcon
    have h2 : #↥(Sstarᶜ) ≤ κ := (Set.Finite.lt_aleph0 hFfin).le.trans hκ
    have h3 : #↥Sstar + #↥(Sstarᶜ) ≤ κ + κ := add_le_add h1 h2
    rw [Cardinal.add_eq_self hκ] at h3
    have h4 : Order.succ κ ≤ κ := hT.trans (hcard.trans h3)
    exact not_le_of_gt (Order.lt_succ κ) h4
  refine ⟨Sstar, hle, fun t ↦ ?_⟩
  have hinf : {u | t.val < u}.Infinite := t.property
  have hne : {u | t.val < u}.Nonempty := hinf.nonempty
  set m := wfT.min {u | t.val < u} hne with hm
  have hmmem : t.val < m := WellFounded.min_mem wfT {u | t.val < u} hne
  have hmin : ∀ u, t.val < u → m ≤ u :=
    fun u hu ↦ not_lt.mp (wfT.not_lt_min {u | t.val < u} hu)
  have hsub : {u | t.val < u} ⊆ {m} ∪ {u | m < u} := by
    intro u hu
    simp only [Set.mem_union, Set.mem_singleton_iff]
    rcases lt_or_eq_of_le (hmin u hu) with hlt | heq
    · exact Or.inr hlt
    · exact Or.inl heq.symm
  have hminf : {u | m < u}.Infinite := by
    by_contra hcon
    have hfin : {u | m < u}.Finite := Classical.byContradiction hcon
    have hunfin : ({m} ∪ {u | m < u}).Finite := (Set.finite_singleton m).union hfin
    have hsub2 : {u | t.val < u}.Finite := hunfin.subset hsub
    exact hinf hsub2
  have hmS : m ∈ Sstar := hminf
  exact ⟨⟨m, hmS⟩, hmmem⟩

/-- Elements of `Ordinal.ToType` are determined by their underlying ordinals. -/
private theorem toType_eq_of_ord_eq {μ : Ordinal.{u}} {x y : μ.ToType}
    (h : (x : Ordinal) = (y : Ordinal)) : x = y := by
  have h1 : x.toOrd = y.toOrd := Subtype.ext h
  have hx : x = Ordinal.ToType.mk x.toOrd := (OrderIso.apply_symm_apply _ _).symm
  have hy : y = Ordinal.ToType.mk y.toOrd := (OrderIso.apply_symm_apply _ _).symm
  rw [hx, hy, h1]

/-- No strictly increasing `κ⁺`-sequence in the lexicographic order on functions from an
ordinal `o ≤ κ`. Proof by induction on `o`: consecutive differences pigeonhole into a
fibre, whose initial segments form a strictly increasing sequence for a smaller ordinal. -/
private theorem no_strictIncr_lexLt_aux (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ)
    (o : Ordinal.{u}) :
    o ≤ κ.ord →
    ∀ (T : Type u) [LinearOrder T] (_ : WellFounded ((· < ·) : T → T → Prop))
      (_ : Order.succ κ ≤ #T) (g : T → (o.ToType → Bool)),
      (∀ s t : T, s < t → lexLt (g s) (g t)) → False := by
  refine WellFounded.induction (C := fun μ : Ordinal.{u} ↦ μ ≤ κ.ord →
    ∀ (T : Type u) [LinearOrder T] (_ : WellFounded ((· < ·) : T → T → Prop))
      (_ : Order.succ κ ≤ #T) (g : T → (μ.ToType → Bool)),
      (∀ s t : T, s < t → lexLt (g s) (g t)) → False) wellFounded_lt o ?_
  intro μ IH hμ T _ wfT hT g hmono
  obtain ⟨S, hS, hnomax⟩ := exists_nomax_subset κ hκ T wfT hT
  have wfS : WellFounded ((· < ·) : ↥S → ↥S → Prop) :=
    WellFounded.onFun (f := Subtype.val) wfT
  set succS : ↥S → ↥S := fun t ↦ wfS.min {u | t < u} (hnomax t) with hsuccSdef
  have hsucc_lt : ∀ t : ↥S, t < succS t :=
    fun t ↦ WellFounded.min_mem wfS {u | t < u} (hnomax t)
  have hsucc_le : ∀ t u : ↥S, t < u → succS t ≤ u :=
    fun t u hu ↦ not_lt.mp (wfS.not_lt_min {u | t < u} hu)
  have hex : ∀ t : ↥S, ∃ x, g t.val x ≠ g (succS t).val x := fun t ↦
    Function.ne_iff.mp (lexLt_ne (hmono t.val (succS t).val (hsucc_lt t)))
  set δmap : ↥S → μ.ToType :=
    fun t ↦ firstDiff (g t.val) (g (succS t).val) (hex t) with hδmapdef
  have hval : ∀ t : ↥S,
      g t.val (δmap t) = false ∧ g (succS t).val (δmap t) = true := by
    intro t
    have hlt := hmono t.val (succS t).val (hsucc_lt t)
    have hfv := lexLt_firstDiff_values hlt
    exact hfv
  have hcard : #(μ.ToType) ≤ κ := by
    have h := Ordinal.card_le_card hμ
    rw [Cardinal.card_ord] at h
    rwa [Cardinal.mk_toType]
  have h2 : #(μ.ToType) < ((Order.succ κ).ord.cof : Cardinal) :=
    lt_of_le_of_lt hcard
      (lt_of_lt_of_le (Order.lt_succ κ) (Cardinal.isRegular_succ hκ).le_cof_ord)
  obtain ⟨δ, hδ⟩ := Cardinal.infinite_pigeonhole_card δmap (Order.succ κ) hS
    (hκ.trans (Order.le_succ _)) h2
  have hFmem : ∀ t : ↥S, t ∈ δmap ⁻¹' {δ} → δmap t = δ := fun t ht ↦
    Set.mem_singleton_iff.mp (Set.mem_preimage.mp ht)
  have hFval : ∀ t : ↥(δmap ⁻¹' {δ}),
      g t.val.val δ = false ∧ g (succS t.val).val δ = true := by
    intro t
    have ht : δmap t.val = δ := hFmem t.val t.property
    have h1 := (hval t.val).1
    have h2v := (hval t.val).2
    rw [ht] at h1 h2v
    exact ⟨h1, h2v⟩
  have hnonconsec : ∀ t : ↥(δmap ⁻¹' {δ}), succS t.val ∉ δmap ⁻¹' {δ} := by
    intro t htF
    have ht : δmap t.val = δ := hFmem t.val t.property
    have hs : δmap (succS t.val) = δ := hFmem (succS t.val) htF
    have h1 : g (succS t.val).val δ = true := by
      have h := (hval t.val).2
      rw [ht] at h
      exact h
    have h2v : g (succS t.val).val δ = false := by
      have h := (hval (succS t.val)).1
      rw [hs] at h
      exact h
    rw [h1] at h2v
    exact Bool.false_ne_true h2v.symm
  set seg : ↥(δmap ⁻¹' {δ}) → (((δ : Ordinal)).ToType → Bool) :=
    fun t y ↦ g t.val.val (toTypeRes δ y) with hsegdef
  have hsegmono : ∀ s t : ↥(δmap ⁻¹' {δ}), s < t → lexLt (seg s) (seg t) := by
    intro s t hst
    have hst' : s.val.val < t.val.val := hst
    obtain ⟨Δst, hagree, hfst, hgst⟩ := hmono s.val.val t.val.val hst'
    rcases lt_trichotomy Δst δ with hlt | heq | hgt
    · have hΔδ : (Δst : Ordinal) < (δ : Ordinal) := by
        rwa [← toType_lt_iff]
      set Δ' : ((δ : Ordinal)).ToType :=
        Ordinal.ToType.mk ⟨(Δst : Ordinal), Set.mem_Iio.mpr hΔδ⟩ with hΔ'def
      have hΔ'o : (Δ' : Ordinal) = (Δst : Ordinal) := by
        simp only [hΔ'def, Ordinal.ToType.toOrd, OrderIso.symm_apply_apply]
      have hcoe : toTypeRes δ Δ' = Δst := by
        apply toType_eq_of_ord_eq
        rw [toTypeRes_ord]
        exact hΔ'o
      refine ⟨Δ', ?_, ?_, ?_⟩
      · intro y hy
        have hyo : (y : Ordinal) < (Δ' : Ordinal) := toType_lt_iff.mp hy
        rw [hΔ'o] at hyo
        have hcoelt : toTypeRes δ y < Δst := by
          rw [toType_lt_iff, toTypeRes_ord]
          exact hyo
        simp only [hsegdef]
        exact hagree _ hcoelt
      · simp only [hsegdef]
        rw [hcoe]
        exact hfst
      · simp only [hsegdef]
        rw [hcoe]
        exact hgst
    · exfalso
      rw [heq] at hgst
      rw [(hFval t).1] at hgst
      exact Bool.false_ne_true hgst
    · exfalso
      have hseg_eq : seg s = seg t := by
        funext y
        simp only [hsegdef]
        apply hagree
        have h1 : toTypeRes δ y < δ := by
          rw [toType_lt_iff, toTypeRes_ord]
          exact Set.mem_Iio.mp y.toOrd.property
        exact lt_trans h1 hgt
      have hsucc_agree : ∀ x : μ.ToType, x < δ →
          g (succS s.val).val x = g s.val.val x := by
        intro x hx
        have ht : δmap s.val = δ := hFmem s.val s.property
        have hx' : x < firstDiff (g s.val.val) (g (succS s.val).val) (hex s.val) := by
          change x < δmap s.val
          rw [ht]
          exact hx
        exact (firstDiff_eq_of_lt hx').symm
      have hst_agree : ∀ x : μ.ToType, x < δ →
          g s.val.val x = g t.val.val x := by
        intro x hx
        have hxo : (x : Ordinal) < (δ : Ordinal) := toType_lt_iff.mp hx
        set y : ((δ : Ordinal)).ToType :=
          Ordinal.ToType.mk ⟨(x : Ordinal), Set.mem_Iio.mpr hxo⟩ with hydef
        have hyo : (y : Ordinal) = (x : Ordinal) := by
          simp only [hydef, Ordinal.ToType.toOrd, OrderIso.symm_apply_apply]
        have hxy : x = toTypeRes δ y := by
          apply toType_eq_of_ord_eq
          rw [toTypeRes_ord, hyo]
        have hseg_y := congrFun hseg_eq y
        simp only [hsegdef] at hseg_y
        rw [← hxy] at hseg_y
        exact hseg_y
      have hvt : succS s.val < t.val := by
        have hle2 : succS s.val ≤ t.val := hsucc_le s.val t.val hst
        have hne2 : succS s.val ≠ t.val := by
          intro hcon
          have htF : t.val ∈ δmap ⁻¹' {δ} := t.property
          rw [← hcon] at htF
          exact hnonconsec s htF
        exact lt_of_le_of_ne hle2 hne2
      have hlt_vt := hmono (succS s.val).val t.val.val hvt
      have hΔ'val := lexLt_firstDiff_values hlt_vt
      have hΔ'le : firstDiff (g (succS s.val).val) (g t.val.val)
          (lexLt_exists hlt_vt) ≤ δ := by
        apply firstDiff_le
        have h1d : g (succS s.val).val δ = true := (hFval s).2
        have h2d : g t.val.val δ = false := (hFval t).1
        rw [h1d, h2d]
        exact Ne.symm Bool.false_ne_true
      rcases eq_or_lt_of_le hΔ'le with heq2 | hlt2
      · rw [heq2] at hΔ'val
        have hfib : g (succS s.val).val δ = true := (hFval s).2
        rw [hfib] at hΔ'val
        exact Bool.false_ne_true hΔ'val.1.symm
      · have hcon3 : g (succS s.val).val
              (firstDiff (g (succS s.val).val) (g t.val.val) (lexLt_exists hlt_vt)) =
            g t.val.val
              (firstDiff (g (succS s.val).val) (g t.val.val) (lexLt_exists hlt_vt)) :=
          (hsucc_agree _ hlt2).trans (hst_agree _ hlt2)
        rw [hΔ'val.1, hΔ'val.2] at hcon3
        exact Bool.false_ne_true hcon3
  have hδμ : (δ : Ordinal) < μ := Set.mem_Iio.mp δ.toOrd.property
  have hFo : (δ : Ordinal) ≤ κ.ord := (le_of_lt hδμ).trans hμ
  have wfF : WellFounded ((· < ·) : ↥(δmap ⁻¹' {δ}) → ↥(δmap ⁻¹' {δ}) → Prop) :=
    WellFounded.onFun (f := Subtype.val) wfS
  exact IH (δ : Ordinal) hδμ hFo ↥(δmap ⁻¹' {δ}) wfF hδ seg hsegmono

open scoped Classical in
/-- Ordered-pair colour: `true` when the earlier-enumerated function is `true` at the
first difference. -/
private noncomputable def pairColoringOrdered (κ : Cardinal.{u})
    (E : (κ.ord.ToType → Bool) ≃ (((2 : Cardinal.{u}) ^ κ).ord.ToType))
    (x y : κ.ord.ToType → Bool) (hne : x ≠ y) : ULift.{u} Bool :=
  if E x < E y then ULift.up (decide (x (firstDiff x y (Function.ne_iff.mp hne)) = true))
  else ULift.up (decide (y (firstDiff x y (Function.ne_iff.mp hne)) = true))

/-- The ordered-pair colour is symmetric. -/
private theorem pairColoringOrdered_symm (κ : Cardinal.{u})
    (E : (κ.ord.ToType → Bool) ≃ (((2 : Cardinal.{u}) ^ κ).ord.ToType))
    (x y : κ.ord.ToType → Bool) (hne : x ≠ y) :
    pairColoringOrdered κ E x y hne
      = pairColoringOrdered κ E y x (Ne.symm hne) := by
  have hE : E x ≠ E y := fun h ↦ hne (E.injective h)
  rcases lt_or_gt_of_ne hE with hlt | hgt
  · simp only [pairColoringOrdered, ite_eq_left hlt, ite_eq_right (not_lt_of_gt hlt)]
    exact congrArg (fun D ↦ ULift.up (decide (x D = true))) firstDiff_symm
  · simp only [pairColoringOrdered, ite_eq_right (not_lt_of_gt hgt), ite_eq_left hgt]
    exact congrArg (fun D ↦ ULift.up (decide (y D = true))) firstDiff_symm

/-- Unordered-pair colour obtained from the ordered-pair colour. -/
private noncomputable def pairColoring (κ : Cardinal.{u})
    (E : (κ.ord.ToType → Bool) ≃ (((2 : Cardinal.{u}) ^ κ).ord.ToType))
    (s : {s : Set (κ.ord.ToType → Bool) // #s = 2}) : ULift.{u} Bool :=
  pairColoringOrdered κ E (exists_ne_pair s.property).choose
    (exists_ne_pair s.property).choose_spec.choose
    (exists_ne_pair s.property).choose_spec.choose_spec.1

/-- The unordered-pair colour agrees with the ordered-pair colour on any presentation. -/
private theorem pairColoring_eq (κ : Cardinal.{u})
    (E : (κ.ord.ToType → Bool) ≃ (((2 : Cardinal.{u}) ^ κ).ord.ToType))
    (s : {s : Set (κ.ord.ToType → Bool) // #s = 2})
    (x y : κ.ord.ToType → Bool) (hne : x ≠ y) (hpair : s.val = {x, y}) :
    pairColoring κ E s = pairColoringOrdered κ E x y hne := by
  unfold pairColoring
  set xc := (exists_ne_pair s.property).choose with hxcdef
  set h2 := (exists_ne_pair s.property).choose_spec with h2def
  set yc := h2.choose with hycdef
  have hspec := h2.choose_spec
  rw [← hycdef] at hspec
  have hx : x = xc ∨ x = yc := by
    have hxmem : x ∈ s.val := by rw [hpair]; simp
    rw [hspec.2] at hxmem
    simpa using hxmem
  have hy : y = xc ∨ y = yc := by
    have hymem : y ∈ s.val := by rw [hpair]; simp
    rw [hspec.2] at hymem
    simpa using hymem
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hne
  · rfl
  · exact pairColoringOrdered_symm κ E xc yc _
  · exact absurd rfl hne

/-- The pair colouring has no homogeneous set of size `κ⁺`: such a set would give a
strictly monotone `κ⁺`-sequence in the lexicographic order. -/
private theorem not_homogeneous_pairColoring (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ)
    (E : (κ.ord.ToType → Bool) ≃ (((2 : Cardinal.{u}) ^ κ).ord.ToType))
    (a : ULift.{u} Bool) (H : Set (κ.ord.ToType → Bool))
    (hH : #H = Order.succ κ)
    (hhom : ∀ s : {s : Set (κ.ord.ToType → Bool) // #s = 2},
      s.val ⊆ H → pairColoring κ E s = a) : False := by
  set H' : Set (((2 : Cardinal.{u}) ^ κ).ord.ToType) := E '' H with hH'def
  have hcardEq : #↥H' = Order.succ κ := by
    rw [hH'def, Cardinal.mk_image_eq E.injective, hH]
  have hcard : Order.succ κ ≤ #↥H' := hcardEq.symm.le
  have wfH' : WellFounded ((· < ·) : ↥H' → ↥H' → Prop) :=
    WellFounded.onFun (f := Subtype.val) wellFounded_lt
  set g : ↥H' → (κ.ord.ToType → Bool) := fun t ↦ E.symm t.val with hgdef
  have hgmem : ∀ t : ↥H', g t ∈ H := by
    intro t
    have ht2 : t.val ∈ E '' H := t.property
    obtain ⟨h, hh, heh⟩ := (Set.mem_image _ _ _).mp ht2
    have hsymm : g t = h := by
      simp only [hgdef, ← heh, Equiv.symm_apply_apply]
    rw [hsymm]
    exact hh
  have hEcancel : ∀ t : ↥H', E (g t) = t.val := by
    intro t
    simp only [hgdef, Equiv.apply_symm_apply]
  have hpaircol : ∀ s t : ↥H', s < t → ∃ hne : g s ≠ g t,
      ULift.up (decide (g s (firstDiff (g s) (g t)
        (Function.ne_iff.mp hne)) = true)) = a := by
    intro s t hst
    have hne : g s ≠ g t := by
      intro hcon
      have hst' : s ≠ t := ne_of_lt hst
      apply hst'
      apply Subtype.ext
      have e1 := hEcancel s
      have e2 := hEcancel t
      rw [hcon] at e1
      exact e1.symm.trans e2
    refine ⟨hne, ?_⟩
    set s0 : {s : Set (κ.ord.ToType → Bool) // #s = 2} :=
      ⟨{g s, g t}, mk_ne_pair hne⟩ with hs0def
    have hsub : s0.val ⊆ H := by
      intro z hz
      simp only [hs0def, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact hgmem s
      · exact hgmem t
    have hcol := hhom s0 hsub
    rw [pairColoring_eq κ E s0 (g s) (g t) hne rfl] at hcol
    have hEs : E (g s) < E (g t) := by rw [hEcancel s, hEcancel t]; exact hst
    simp only [pairColoringOrdered, ite_eq_left hEs] at hcol
    exact hcol
  cases ha : a.down with
  | false =>
    have hmono : ∀ s t : ↥H', s < t → lexLt (g s) (g t) := by
      intro s t hst
      obtain ⟨hne, hcol⟩ := hpaircol s t hst
      set Δ := firstDiff (g s) (g t) (Function.ne_iff.mp hne) with hΔdef
      have hdec : decide (g s Δ = true) = false := by
        have hdown := congrArg ULift.down hcol
        rw [ha] at hdown
        exact hdown
      have hns : ¬ (g s Δ = true) := of_decide_eq_false hdec
      have hfs : g s Δ = false := Bool.eq_false_of_ne_true hns
      have hneΔ : g s Δ ≠ g t Δ := firstDiff_ne
      have hgt : g t Δ = true :=
        Bool.eq_true_of_ne_false (fun hh ↦ hneΔ (hfs.trans hh.symm))
      exact ⟨Δ, fun x hx ↦ firstDiff_eq_of_lt hx, hfs, hgt⟩
    exact no_strictIncr_lexLt_aux κ hκ (κ.ord) le_rfl ↥H' wfH' hcard g hmono
  | true =>
    set g' : ↥H' → (κ.ord.ToType → Bool) := fun t x ↦ !(g t x) with hg'def
    have hmono : ∀ s t : ↥H', s < t → lexLt (g' s) (g' t) := by
      intro s t hst
      obtain ⟨hne, hcol⟩ := hpaircol s t hst
      set Δ := firstDiff (g s) (g t) (Function.ne_iff.mp hne) with hΔdef
      have hdec : decide (g s Δ = true) = true := by
        have hdown := congrArg ULift.down hcol
        rw [ha] at hdown
        exact hdown
      have hts : g s Δ = true := of_decide_eq_true hdec
      have hneΔ : g s Δ ≠ g t Δ := firstDiff_ne
      have hgf : g t Δ = false :=
        Bool.eq_false_of_ne_true (fun hh ↦ hneΔ (hts.trans hh.symm))
      refine ⟨Δ, ?_, ?_, ?_⟩
      · intro x hx
        simp only [hg'def]
        exact congrArg Bool.not (firstDiff_eq_of_lt hx)
      · simp [hg'def, hts]
      · simp [hg'def, hgf]
    exact no_strictIncr_lexLt_aux κ hκ (κ.ord) le_rfl ↥H' wfH' hcard g' hmono

/-- A bad colouring pulls back along an injection: if the pairs of `X` have a colouring
with no homogeneous `κ⁺`-set, so do the pairs of any type injecting into `X`. -/
private theorem pullback_bad {X Y : Type u} (κ : Cardinal.{u})
    (i : Y → X) (hi : Function.Injective i)
    (c : {s : Set X // #s = 2} → ULift.{u} Bool)
    (hbad : ∀ (a : ULift.{u} Bool) (H : Set X), #H = Order.succ κ →
      (∀ s : {s : Set X // #s = 2}, s.val ⊆ H → c s = a) → False) :
    ∃ c' : {t : Set Y // #t = 2} → ULift.{u} Bool,
      ∀ (a : ULift.{u} Bool) (H' : Set Y), #H' = Order.succ κ →
        (∀ t : {t : Set Y // #t = 2}, t.val ⊆ H' → c' t = a) → False := by
  refine ⟨fun t ↦ c ⟨i '' t.val, by rw [Cardinal.mk_image_eq hi, t.property]⟩, ?_⟩
  intro a H' hH' hhom'
  set H : Set X := i '' H' with hHdef
  have hH : #H = Order.succ κ := by
    rw [hHdef, Cardinal.mk_image_eq hi, hH']
  apply hbad a H hH
  intro s hs
  obtain ⟨x, y, hne, hpair⟩ := exists_ne_pair s.property
  have hxmem : x ∈ H := hs (by rw [hpair]; simp)
  have hymem : y ∈ H := hs (by rw [hpair]; simp)
  have hxmem2 : x ∈ i '' H' := hxmem
  have hymem2 : y ∈ i '' H' := hymem
  obtain ⟨x', hx'H', hxx'⟩ := (Set.mem_image _ _ _).mp hxmem2
  obtain ⟨y', hy'H', hyy'⟩ := (Set.mem_image _ _ _).mp hymem2
  have hne' : x' ≠ y' := fun h ↦ hne (by rw [← hxx', ← hyy', h])
  have hsub' : ({x', y'} : Set Y) ⊆ H' := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hx'H'
    · exact hy'H'
  have hmem := hhom' ⟨{x', y'}, mk_ne_pair hne'⟩ hsub'
  have hseq : s.val = i '' ({x', y'} : Set Y) := by
    rw [hpair, ← hxx', ← hyy', Set.image_pair]
  have hssub : s = ⟨i '' ({x', y'} : Set Y),
      by rw [← hseq]; exact s.property⟩ := Subtype.ext hseq
  rw [hssub]
  exact hmem

/-- **No homogeneous set of successor cardinality.** For every infinite cardinal `κ`, there is
a two-colouring of the two-element subsets of `2 ^ κ` with no homogeneous set of cardinality
`Order.succ κ`: `2 ^ κ ↛ (κ⁺, κ⁺)²`. Consequently `κ⁺ ↛ (κ⁺, κ⁺)²`; taking `κ = ℵ₀` gives
`ℵ₁ ↛ (ℵ₁)²₂`, so Ramsey's theorem for pairs fails at `ℵ₁`.
Infinitude and Cantor's theorem ensure that the parameters of both negative partition relations
are admissible.

Source: J. D. Monk, *Notes on Set Theory*, University of Colorado Boulder, July 22, 2024,
Chapter 24, Theorem 24.5 (using Theorem 21.5) and Corollary 24.6,
http://euclid.colorado.edu/~monkd/full.pdf. -/
public theorem not_partitionRelation_two_power_of_aleph0_le
    (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    (¬ MetaMathlibExt.PartitionRelation ((2 : Cardinal.{u}) ^ κ) 2 2
      (fun _ ↦ Order.succ κ)) ∧
    (¬ MetaMathlibExt.PartitionRelation (Order.succ κ) 2 2 (fun _ ↦ Order.succ κ)) := by
  have hX : #(κ.ord.ToType → Bool) = (2 : Cardinal.{u}) ^ κ := by
    rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_bool, Cardinal.lift_two,
      Cardinal.mk_toType, Cardinal.card_ord, Cardinal.lift_uzero]
  have hX' : #(κ.ord.ToType → Bool) = #(((2 : Cardinal.{u}) ^ κ).ord.ToType) := by
    rw [hX, Cardinal.mk_toType, Cardinal.card_ord]
  obtain ⟨E⟩ := Cardinal.eq.mp hX'
  obtain ⟨d⟩ : Nonempty (ULift.{u} Bool ≃ ((2 : Cardinal.{u}).ord.ToType)) :=
    Cardinal.eq.mp (by simp)
  have hκ2κ : Order.succ κ ≤ (2 : Cardinal.{u}) ^ κ :=
    Order.succ_le_iff.mpr (Cardinal.cantor κ)
  have hpart1 : ¬ MetaMathlibExt.PartitionRelation ((2 : Cardinal.{u}) ^ κ) 2 2
      (fun _ ↦ Order.succ κ) := by
    intro hPR
    rw [MetaMathlibExt.partitionRelation_iff_forall_coloring hX d] at hPR
    obtain ⟨-, -, hcol⟩ := hPR
    obtain ⟨a, H, hH, hhom⟩ := hcol (pairColoring κ E)
    exact not_homogeneous_pairColoring κ hκ E a H hH hhom
  have hpart2 : ¬ MetaMathlibExt.PartitionRelation (Order.succ κ) 2 2
      (fun _ ↦ Order.succ κ) := by
    have hX2 : #(((Order.succ κ).ord).ToType) = Order.succ κ := by
      rw [Cardinal.mk_toType, Cardinal.card_ord]
    have hle : #(((Order.succ κ).ord).ToType) ≤ #(κ.ord.ToType → Bool) := by
      rw [hX2, hX]
      exact hκ2κ
    obtain ⟨St, hSt⟩ := Cardinal.le_mk_iff_exists_set.1 hle
    obtain ⟨e⟩ := Cardinal.eq.mp hSt.symm
    set i' : (((Order.succ κ).ord).ToType) → (κ.ord.ToType → Bool) :=
      fun t ↦ (e t).val with hi'def
    have hi'inj : Function.Injective i' := by
      intro a b hab
      simp only [hi'def] at hab
      exact e.injective (Subtype.ext hab)
    obtain ⟨c', hbad'⟩ := pullback_bad κ i' hi'inj (pairColoring κ E)
      (not_homogeneous_pairColoring κ hκ E)
    intro hPR
    rw [MetaMathlibExt.partitionRelation_iff_forall_coloring hX2 d] at hPR
    obtain ⟨-, -, hcol⟩ := hPR
    obtain ⟨a, H', hH', hhom'⟩ := hcol c'
    exact hbad' a H' hH' hhom'
  exact ⟨hpart1, hpart2⟩

end MathlibExt.SetTheory.InfinitaryCombinatoricsWanted
