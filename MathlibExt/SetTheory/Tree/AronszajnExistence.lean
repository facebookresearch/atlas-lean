/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.SetTheory.Tree.Aronszajn
public import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-!
# Existence of an Aronszajn tree

We construct a coherent sequence of injections into `ℕ`, one for each proper initial segment
of `ω₁`. The injections agree with earlier ones up to finite changes. At a limit stage we
join extensions of a cofinal sequence of prefixes, reserving a fresh unused value at every
step so the union still has infinitely many unused values. A finite permutation of values
makes each extension agree with the preceding prefix and respect the reserved values.

The level at a cutoff is the set of finite modifications of its chosen injection. Each
level is nonempty and countable, and the extension order is closed under restriction.
To count a chain, assign a nonmaximal prefix the value at its cutoff in a larger prefix.
Comparability makes the value independent of the extension and the assignment injective.
A greatest prefix, if present, gets one extra code.

Source: J. D. Monk, *Notes on Set Theory*, Theorem 22.3 (July 22, 2024),
<https://euclid.colorado.edu/~monkd/full.pdf>.
-/

namespace MetaMathlibExt

open Set

universe u

/-- An injection from the proper initial segment below `cutoff` into `ℕ`. The function is
normalized to zero outside that segment. -/
@[ext] structure NatInjectionPrefix (α : Type u) [Preorder α] where
  cutoff : α
  value : α → ℕ
  value_of_not_lt : ∀ a, ¬ a < cutoff → value a = 0
  injOn : Set.InjOn value (Iio cutoff)

namespace NatInjectionPrefix

variable {α : Type u} [LinearOrder α]

instance : PartialOrder (NatInjectionPrefix α) where
  le s t := s.cutoff ≤ t.cutoff ∧ Set.EqOn s.value t.value (Iio s.cutoff)
  le_refl _ := ⟨le_rfl, fun _ _ => rfl⟩
  le_trans s t r hst htr :=
    ⟨hst.1.trans htr.1, fun _ h => (hst.2 h).trans (htr.2 (h.trans_le hst.1))⟩
  le_antisymm s t hst hts := by
    have hc : s.cutoff = t.cutoff := le_antisymm hst.1 hts.1
    apply NatInjectionPrefix.ext hc
    funext x
    by_cases hx : x < s.cutoff
    · exact hst.2 hx
    · exact (s.value_of_not_lt x hx).trans (t.value_of_not_lt x (hc ▸ hx)).symm

/-- The extension order compares the cutoffs and agrees on the shorter initial segment. -/
theorem le_def {s t : NatInjectionPrefix α} :
    s ≤ t ↔ s.cutoff ≤ t.cutoff ∧ Set.EqOn s.value t.value (Iio s.cutoff) := Iff.rfl

/-- The restriction of a prefix to the proper initial segment below `a`. -/
def restrict (s : NatInjectionPrefix α) (a : α) (h : a ≤ s.cutoff) : NatInjectionPrefix α where
  cutoff := a
  value x := if x < a then s.value x else 0
  value_of_not_lt _ hx := by simp [hx]
  injOn := by
    intro x hx y hy hxy
    change x < a at hx
    change y < a at hy
    exact s.injOn (hx.trans_le h) (hy.trans_le h) (by simpa [hx, hy] using hxy)

@[simp] theorem cutoff_restrict (s : NatInjectionPrefix α) (a : α) (h : a ≤ s.cutoff) :
    (s.restrict a h).cutoff = a := rfl

/-- The restriction is below the original prefix in the extension order. -/
theorem restrict_le (s : NatInjectionPrefix α) (a : α) (h : a ≤ s.cutoff) :
    s.restrict a h ≤ s := ⟨h, fun x hx => by
      change (if x < a then s.value x else 0) = s.value x
      simp [show x < a from hx]⟩

/-- A prefix of a fixed prefix is determined by its cutoff. -/
theorem eq_restrict_of_le {s t : NatInjectionPrefix α} (h : s ≤ t) :
    s = t.restrict s.cutoff h.1 := by
  refine NatInjectionPrefix.ext ?_ ?_
  · rfl
  funext x
  by_cases hx : x < s.cutoff
  · simpa [restrict, hx] using h.2 hx
  · simpa [restrict, hx] using s.value_of_not_lt x hx

/-- Strict extension is extension to a strictly larger cutoff. -/
theorem lt_iff {s t : NatInjectionPrefix α} : s < t ↔ s ≤ t ∧ s.cutoff < t.cutoff := by
  constructor
  · intro h
    refine ⟨h.le, lt_of_le_of_ne h.le.1 ?_⟩
    intro he
    apply h.ne
    apply NatInjectionPrefix.ext he
    funext x
    by_cases hx : x < s.cutoff
    · exact h.le.2 hx
    · exact (s.value_of_not_lt x hx).trans (t.value_of_not_lt x (he ▸ hx)).symm
  · rintro ⟨h, hc⟩
    exact lt_of_le_not_ge h (fun k => hc.not_ge k.1)

instance [WellFoundedLT α] : WellFoundedLT (NatInjectionPrefix α) :=
  Subrelation.wf (fun {_ _} h => (lt_iff.mp h).2) (InvImage.wf cutoff wellFounded_lt)

/-- Predecessors of any prefix are pairwise comparable. -/
theorem isTree [WellFoundedLT α] : IsTree (NatInjectionPrefix α) := by
  intro t s hs r hr _
  have hs' := (lt_iff.mp hs).1
  have hr' := (lt_iff.mp hr).1
  rw [eq_restrict_of_le hs', eq_restrict_of_le hr']
  have hmono {a b : α} (ha : a ≤ t.cutoff) (hb : b ≤ t.cutoff) (h : a ≤ b) :
      t.restrict a ha ≤ t.restrict b hb := by
    refine ⟨h, fun x hx => ?_⟩
    change x < a at hx
    simp [restrict, hx, hx.trans_le h]
  exact (le_total s.cutoff r.cutoff).imp (hmono hs'.1 hr'.1) (hmono hr'.1 hs'.1)

/-- Every chain of injection prefixes is countable, with no restriction on the size of its
ambient well-order. -/
theorem countable_of_isChain {C : Set (NatInjectionPrefix α)} (hC : IsChain (· ≤ ·) C) :
    C.Countable := by
  classical
  let next (s : C) := ∃ t : C, (s : NatInjectionPrefix α) < t
  let code (s : C) : Option ℕ :=
    if h : next s then some ((h.choose : NatInjectionPrefix α).value s.val.cutoff) else none
  have comp (s t : C) : s.val ≤ t.val ∨ t.val ≤ s.val := by
    by_cases h : s.val = t.val
    · exact Or.inl h.le
    · exact hC s.property t.property h
  have different {s t : C} (hst : s.val < t.val) : code s ≠ code t := by
    have hs : next s := ⟨t, hst⟩
    have hsc := (lt_iff.mp hst).2
    by_cases ht : next t
    · have hp := (lt_iff.mp hs.choose_spec).2
      have hq := (lt_iff.mp ht.choose_spec).2
      have hvalue : hs.choose.val.value s.val.cutoff = ht.choose.val.value s.val.cutoff := by
        rcases comp hs.choose ht.choose with h | h
        · exact h.2 hp
        · exact (h.2 (hsc.trans hq)).symm
      intro h
      have he : hs.choose.val.value s.val.cutoff = ht.choose.val.value t.val.cutoff := by
        simpa [code, hs, ht] using h
      exact hsc.ne (ht.choose.val.injOn (hsc.trans hq) hq (hvalue.symm.trans he))
    · simp [code, hs, ht]
  have hinj : Function.Injective code := by
    intro s t h
    by_contra hne
    have hne' : s.val ≠ t.val := fun he => hne (Subtype.ext he)
    rcases comp s t with hst | hts
    · exact different (lt_of_le_of_ne hst hne') h
    · exact different (lt_of_le_of_ne hts hne'.symm) h.symm
  exact hinj.countable

/-- In a restriction-closed family, the rank of a prefix is the rank of its cutoff in the
ambient well-order. -/
theorem rank_eq_cutoff_rank [WellFoundedLT α] {T : Set (NatInjectionPrefix α)}
    (hT : IsLowerSet T) (t : T) :
    WellFounded.rank LT.lt t = WellFounded.rank LT.lt t.val.cutoff := by
  refine (wellFounded_lt (α := T)).induction
    (C := fun t => WellFounded.rank LT.lt t = WellFounded.rank LT.lt t.val.cutoff) t ?_
  intro t ih
  rw [WellFounded.rank_eq LT.lt t, WellFounded.rank_eq LT.lt t.val.cutoff]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro a
    have ha : a.val.val < t.val := a.property
    rw [ih a.val a.property]
    exact Ordinal.le_iSup _ (⟨a.val.val.cutoff, (lt_iff.mp ha).2⟩ : Iio t.val.cutoff)
  · apply Ordinal.iSup_le
    intro a
    let r : T := ⟨t.val.restrict a.val a.property.le,
      hT (restrict_le t.val a.val a.property.le) t.property⟩
    have hrt : r < t := NatInjectionPrefix.lt_iff.mpr
      ⟨restrict_le t.val a.val a.property.le, a.property⟩
    have hcode : WellFounded.rank LT.lt a.val = WellFounded.rank LT.lt r := (ih r hrt).symm
    rw [hcode]
    exact Ordinal.le_iSup _ (⟨r, hrt⟩ : Iio t)

/-- Below a countable cutoff, only countably many prefixes agree with a fixed assignment
outside a finite set. The finite graph of the changed coordinates determines the prefix. -/
theorem countable_finite_changes (a : α) (ha : (Iio a).Countable) (f : α → ℕ) :
    {t : NatInjectionPrefix α | t.cutoff = a ∧ {x | t.value x ≠ f x}.Finite}.Countable := by
  classical
  let U : Set (NatInjectionPrefix α) :=
    {t | t.cutoff = a ∧ {x | t.value x ≠ f x}.Finite}
  let _ : Countable (Iio a) := ha
  let g (t : U) : Iio a → Iio a × ℕ := fun x => (x, t.val.value x.val)
  let d (t : U) : Set (Iio a) := Subtype.val ⁻¹' {x | t.val.value x ≠ f x}
  let E := {e : Set (Iio a × ℕ) // e.Finite}
  let _ : Countable E := Set.Countable.ofPred_finite
  let code (t : U) : E := ⟨g t '' d t,
    ((t.property.2).preimage Subtype.val_injective.injOn).image (g t)⟩
  have compare {s t : U} (h : code s = code t) (x : Iio a)
      (hx : s.val.value x.val ≠ f x.val) : s.val.value x.val = t.val.value x.val := by
    have hmem : g s x ∈ g s '' d s := Set.mem_image_of_mem _ hx
    have hbytes : g s '' d s = g t '' d t := congrArg Subtype.val h
    rw [hbytes] at hmem
    obtain ⟨y, _, hy⟩ := hmem
    have hval : y = x := congrArg Prod.fst hy
    subst y
    exact (congrArg Prod.snd hy).symm
  have hi : Function.Injective code := by
    intro s t h
    apply Subtype.ext
    refine NatInjectionPrefix.ext (s.property.1.trans t.property.1.symm) ?_
    funext x
    by_cases hx : x < a
    · let y : Iio a := ⟨x, hx⟩
      by_cases hs : s.val.value x = f x
      · by_cases ht : t.val.value x = f x
        · exact hs.trans ht.symm
        · exact (compare h.symm y ht).symm
      · exact compare h y hs
    · have hs : ¬ x < s.val.cutoff := by rwa [s.property.1]
      have ht : ¬ x < t.val.cutoff := by rwa [t.property.1]
      exact (s.val.value_of_not_lt x hs).trans (t.val.value_of_not_lt x ht).symm
  exact hi.countable

open Cardinal Ordinal

private theorem countable_omega_one_initial_segment
    (a : (ℵ₁ : Cardinal.{u}).ord.ToType) : (Iio a).Countable := by
  have hm : #(Iio a) < (ℵ₁ : Cardinal.{u}) :=
    (Cardinal.mk_Iio_lt a (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])).trans_eq
      (Cardinal.mk_ord_toType _)
  exact Cardinal.mk_le_aleph0_iff.mp (Cardinal.lt_aleph_one_iff.mp hm)

/-- A restriction-closed family of injection prefixes on `ω₁` is Aronszajn if the family
has a nonempty countable level at each cutoff. The countable-level construction is a separate
existence problem; the chain bound does not need any size hypothesis on the family. -/
theorem isAronszajnTree_of_countable_levels
    {T : Set (NatInjectionPrefix (ℵ₁ : Cardinal.{u}).ord.ToType)} (hT : IsLowerSet T)
    (hlevels : ∀ a, {t : T | t.val.cutoff = a}.Nonempty ∧ {t : T | t.val.cutoff = a}.Countable) :
    IsAronszajnTree T := by
  let Ω := (ℵ₁ : Cardinal.{u}).ord.ToType
  let _ : IsWellOrder Ω LT.lt := isWellOrder_lt
  have hΩ : typeLT Ω = (ℵ₁ : Cardinal.{u}).ord := Ordinal.type_toType _
  have hRank (t : T) : WellFounded.rank LT.lt t = Ordinal.typein (α := Ω) LT.lt t.val.cutoff := by
    rw [rank_eq_cutoff_rank hT t, WellFounded.rank_eq_typein]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro t a ha b hb hne
    exact isTree t.val ha hb (fun e => hne (Subtype.ext e))
  · intro t
    refine ⟨typein (α := Ω) LT.lt t.val.cutoff, ?_, hRank t⟩
    exact (typein_lt_type LT.lt (t.val.cutoff : Ω)).trans_eq hΩ
  · intro o ho
    have ho' : o < typeLT Ω := ho.trans_eq hΩ.symm
    let a : Ω := Ordinal.enum LT.lt ⟨o, ho'⟩
    have ha : typein LT.lt a = o := Ordinal.typein_enum LT.lt ho'
    have he : level T o = {t : T | t.val.cutoff = a} := by
      ext t
      change WellFounded.rank LT.lt t = o ↔ t.val.cutoff = a
      rw [hRank, ← ha]
      exact (typein (α := Ω) LT.lt).injective.eq_iff
    rw [he]
    exact ⟨(hlevels a).1, ((Cardinal.mk_le_aleph0_iff).2 (hlevels a).2).trans_lt
      Cardinal.aleph0_lt_aleph_one⟩
  · intro C hC
    have h : IsChain (· ≤ ·) (Subtype.val '' C) := by
      intro a ha b hb hne
      obtain ⟨s, hs, rfl⟩ := ha
      obtain ⟨t, ht, rfl⟩ := hb
      exact hC hs ht (fun e => hne (congrArg Subtype.val e))
    have hc := Set.countable_of_injective_of_countable_image Subtype.val_injective.injOn
      (NatInjectionPrefix.countable_of_isChain h)
    exact ((Cardinal.mk_le_aleph0_iff).2 hc).trans_lt Cardinal.aleph0_lt_aleph_one

/-- A coherent sequence of injection prefixes below `ω₁` yields an Aronszajn tree.
At each cutoff, take the prefixes that differ from the chosen one at only finitely many
coordinates. Coherence makes their union closed under restriction, and finite graphs make the
individual levels countable. -/
theorem exists_aronszajn_tree_of_coherent_prefixes
    (seed : (ℵ₁ : Cardinal.{u}).ord.ToType →
      NatInjectionPrefix (ℵ₁ : Cardinal.{u}).ord.ToType)
    (hcutoff : ∀ a, (seed a).cutoff = a)
    (hcoh : ∀ a b, a ≤ b → {x | x < a ∧ (seed a).value x ≠ (seed b).value x}.Finite) :
    ∃ (T : Type u) (po : PartialOrder T) (wf : @WellFoundedLT T po.toLT),
      @IsAronszajnTree T po wf := by
  let Ω := (ℵ₁ : Cardinal.{u}).ord.ToType
  let T : Set (NatInjectionPrefix Ω) := {s | {x | s.value x ≠ (seed s.cutoff).value x}.Finite}
  have hT : IsLowerSet T := by
    intro t s hst ht
    change {x | t.value x ≠ (seed t.cutoff).value x}.Finite at ht
    change {x | s.value x ≠ (seed s.cutoff).value x}.Finite
    refine (ht.union (hcoh s.cutoff t.cutoff hst.1)).subset ?_
    intro x hx
    change s.value x ≠ (seed s.cutoff).value x at hx
    have hxs : x < s.cutoff := by
      by_contra h
      apply hx
      have hs : ¬ x < (seed s.cutoff).cutoff := by rwa [hcutoff]
      exact (s.value_of_not_lt x h).trans ((seed s.cutoff).value_of_not_lt x hs).symm
    have he : s.value x = t.value x := hst.2 hxs
    by_cases h : t.value x = (seed t.cutoff).value x
    · exact Or.inr ⟨hxs, fun hh => hx (he.trans (h.trans hh.symm))⟩
    · exact Or.inl h
  have hlevels (a : Ω) : {t : T | t.val.cutoff = a}.Nonempty ∧
      {t : T | t.val.cutoff = a}.Countable := by
    constructor
    · have ha : seed a ∈ T := by
        change {x | (seed a).value x ≠ (seed (seed a).cutoff).value x}.Finite
        simp [hcutoff]
      exact ⟨⟨seed a, ha⟩, hcutoff a⟩
    · have hcnt := countable_finite_changes a (countable_omega_one_initial_segment a)
        (seed a).value
      let val : T → NatInjectionPrefix Ω := Subtype.val
      refine (hcnt.preimage (f := val) Subtype.val_injective).mono ?_
      intro t ht
      change t.val.cutoff = a at ht
      refine ⟨ht, ?_⟩
      have hfin := t.property
      change {x | t.val.value x ≠ (seed t.val.cutoff).value x}.Finite at hfin
      change {x | t.val.value x ≠ (seed a).value x}.Finite
      simpa only [ht] using hfin
  exact ⟨T, inferInstance, inferInstance, isAronszajnTree_of_countable_levels hT hlevels⟩

private def usedValues (s : NatInjectionPrefix α) : Set ℕ := s.value '' Iio s.cutoff

private def Omits (s : NatInjectionPrefix α) (F : Finset ℕ) : Prop :=
  ∀ x < s.cutoff, s.value x ∉ F

private theorem usedValues_mono {s t : NatInjectionPrefix α} (h : s ≤ t) :
    usedValues s ⊆ usedValues t := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, hx.trans_le h.1, (h.2 hx).symm⟩

private theorem patch (s t : NatInjectionPrefix α) (hle : s.cutoff ≤ t.cutoff)
    (hfin : {x | x < s.cutoff ∧ s.value x ≠ t.value x}.Finite)
    (ht : (usedValues t)ᶜ.Infinite) (F : Finset ℕ) (hsF : Omits s F) :
    ∃ r : NatInjectionPrefix α, r.cutoff = t.cutoff ∧ s ≤ r ∧
      (usedValues r)ᶜ.Infinite ∧ Omits r F ∧ {x | r.value x ≠ t.value x}.Finite := by
  classical
  let D : Set α := {x | x < s.cutoff ∧ s.value x ≠ t.value x}
  let _ : Finite D := hfin
  let _ : Fintype D := Fintype.ofFinite D
  let _ : Finite (D ⊕ ↥F) := Finite.of_fintype _
  let spare := Set.Infinite.natEmbedding _ ht
  let f : D ⊕ ↥F → ℕ := Sum.elim (fun x => t.value x.val) (fun n => (spare n.val).val)
  let g : D ⊕ ↥F → ℕ := Sum.elim (fun x => s.value x.val) Subtype.val
  have hf : Function.Injective f := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Subtype.ext
          (t.injOn (x.property.1.trans_le hle) (y.property.1.trans_le hle) h))
      | inr y => exact ((spare y.val).property ⟨x, x.property.1.trans_le hle, h⟩).elim
    | inr x =>
      cases y with
      | inl y => exact ((spare x.val).property ⟨y, y.property.1.trans_le hle, h.symm⟩).elim
      | inr y => exact congrArg Sum.inr (Subtype.ext (spare.injective (Subtype.ext h)))
  have hg : Function.Injective g := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Subtype.ext (s.injOn x.property.1 y.property.1 h))
      | inr y =>
        have h' : s.value x = y := h
        exact (hsF x x.property.1 (h'.symm ▸ y.property)).elim
    | inr x =>
      cases y with
      | inl y =>
        have h' : (x : ℕ) = s.value y := h
        exact (hsF y y.property.1 (h' ▸ x.property)).elim
      | inr y => exact congrArg Sum.inr (Subtype.ext h)
  let A := Set.range f ∪ Set.range g
  have hA : A.Finite := (Set.finite_range f).union (Set.finite_range g)
  let fA (x : D ⊕ ↥F) : A := ⟨f x, Or.inl ⟨x, rfl⟩⟩
  let gA (x : D ⊕ ↥F) : A := ⟨g x, Or.inr ⟨x, rfl⟩⟩
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair fA gA
    (fun _ _ h => hf (congrArg Subtype.val h)) (fun _ _ h => hg (congrArg Subtype.val h))
  let π := Equiv.subtypeCongr p (Equiv.refl {n : ℕ // n ∉ A})
  have hπ (x : D ⊕ ↥F) : π (f x) = g x := by
    change π (fA x).val = (gA x).val
    rw [← hp x]
    simp [π, Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_pos (fA x).property]
  have hfix {n : ℕ} (hn : n ∉ A) : π n = n := by
    simp [π, Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_neg hn]
  let v (x : α) := if x < t.cutoff then π (t.value x) else 0
  have hv {x : α} (hx : x < t.cutoff) : v x = π (t.value x) := by simp [v, hx]
  let r : NatInjectionPrefix α := ⟨t.cutoff, v, fun x hx => by simp [v, hx], by
    intro x hx y hy e
    apply t.injOn hx hy
    apply π.injective
    exact (hv hx).symm.trans (e.trans (hv hy))⟩
  refine ⟨r, rfl, ⟨hle, ?_⟩, ?_, ?_, ?_⟩
  · intro x hx
    change x < s.cutoff at hx
    change s.value x = v x
    by_cases hd : x ∈ D
    · exact ((hv (hx.trans_le hle)).trans (hπ (.inl ⟨x, hd⟩))).symm
    · have he : s.value x = t.value x := by
        by_contra h
        exact hd ⟨hx, h⟩
      have hn : t.value x ∉ A := by
        rintro (⟨d | n, e⟩ | ⟨d | n, e⟩)
        · exact hd ((t.injOn (d.property.1.trans_le hle) (hx.trans_le hle) e) ▸ d.property)
        · exact (spare n.val).property ⟨x, hx.trans_le hle, e.symm⟩
        · exact hd ((s.injOn d.property.1 hx (e.trans he.symm)) ▸ d.property)
        · have en : (n : ℕ) = t.value x := e
          exact hsF x hx ((en.trans he.symm) ▸ n.property)
      exact he.trans ((hv (hx.trans_le hle)).trans (hfix hn)).symm
  · refine (ht.image π.injective.injOn).mono ?_
    rintro _ ⟨n, hn, rfl⟩ ⟨x, hx, e⟩
    exact hn ⟨x, hx, π.injective ((hv hx).symm.trans e)⟩
  · intro x hx hmem
    have he := hπ (Sum.inr ⟨r.value x, hmem⟩)
    change π (spare (r.value x)).val = r.value x at he
    exact (spare (r.value x)).property ⟨x, hx, π.injective ((hv hx).symm.trans he.symm)⟩
  · let incl : Iio t.cutoff → ℕ := fun x => t.value x.val
    have hi : Function.Injective incl := fun x y h =>
      Subtype.ext (t.injOn x.property y.property h)
    refine ((hA.preimage (f := incl) hi.injOn).image (Subtype.val : Iio t.cutoff → α)).subset ?_
    intro x hx
    have hxt : x < t.cutoff := by
      by_contra h
      exact hx ((r.value_of_not_lt x h).trans (t.value_of_not_lt x h).symm)
    have ha : t.value x ∈ A := by
      by_contra hn
      exact hx ((hv hxt).trans (hfix hn))
    exact ⟨⟨x, hxt⟩, ha, rfl⟩

private theorem extend_one (s : NatInjectionPrefix α) (a : α) (ha : s.cutoff < a)
    (hmax : ∀ x < a, x ≤ s.cutoff) (hc : (usedValues s)ᶜ.Infinite)
    (F : Finset ℕ) (hF : Omits s F) :
    ∃ t : NatInjectionPrefix α,
      t.cutoff = a ∧ s ≤ t ∧ (usedValues t)ᶜ.Infinite ∧ Omits t F := by
  obtain ⟨n, hn', hnF⟩ := hc.exists_notMem_finset F
  have hn : n ∉ usedValues s := hn'
  let v (x : α) := if x < s.cutoff then s.value x else if x = s.cutoff then n else 0
  have hkeep {x : α} (hx : x < s.cutoff) : v x = s.value x := by simp [v, hx]
  have hnew : v s.cutoff = n := by simp [v]
  have hinj : Set.InjOn v (Iio a) := by
    intro x hx y hy he
    rcases (hmax x hx).lt_or_eq with hxs | rfl <;>
      rcases (hmax y hy).lt_or_eq with hys | rfl
    · exact s.injOn hxs hys ((hkeep hxs).symm.trans (he.trans (hkeep hys)))
    · exact (hn ⟨x, hxs, (hkeep hxs).symm.trans (he.trans hnew)⟩).elim
    · exact (hn ⟨y, hys, (hkeep hys).symm.trans (he.symm.trans hnew)⟩).elim
    · rfl
  let t : NatInjectionPrefix α := ⟨a, v, fun x hx => by
    have h1 : ¬ x < s.cutoff := fun h => hx (h.trans ha)
    have h2 : x ≠ s.cutoff := fun h => hx (h.symm ▸ ha)
    simp [v, h1, h2], hinj⟩
  refine ⟨t, rfl, ⟨ha.le, fun x hx => (hkeep hx).symm⟩, ?_, ?_⟩
  · have hsub : usedValues t ⊆ insert n (usedValues s) := by
      rintro _ ⟨x, hx, rfl⟩
      rcases (hmax x hx).lt_or_eq with h | rfl
      · exact Or.inr ⟨x, h, (hkeep h).symm⟩
      · exact Or.inl hnew
    refine (hc.sdiff (Set.finite_singleton n)).mono ?_
    intro x hx ht
    exact (hsub ht).elim hx.2 hx.1
  · intro x hx
    rcases (hmax x hx).lt_or_eq with h | rfl
    · exact fun e => hF x h (hkeep h ▸ e)
    · exact fun e => hnF (hnew ▸ e)

private theorem glue (a : α) (f : ℕ → NatInjectionPrefix α) (hf : Monotone f)
    (hbelow : ∀ n, (f n).cutoff ≤ a) (hcover : ∀ x < a, ∃ n, x < (f n).cutoff) :
    ∃ t : NatInjectionPrefix α, t.cutoff = a ∧ (∀ n, f n ≤ t) ∧
      usedValues t = ⋃ n, usedValues (f n) := by
  classical
  let v (x : α) := if h : x < a then (f (hcover x h).choose).value x else 0
  have same {x : α} {n m : ℕ} (hn : x < (f n).cutoff) (hm : x < (f m).cutoff) :
      (f n).value x = (f m).value x := by
    rcases le_total n m with h | h
    · exact (hf h).2 hn
    · exact ((hf h).2 hm).symm
  have hv {x : α} {n : ℕ} (hx : x < (f n).cutoff) : (f n).value x = v x := by
    rw [show v x = (f (hcover x (hx.trans_le (hbelow n))).choose).value x by
      simp [v, hx.trans_le (hbelow n)]]
    exact same hx (hcover x (hx.trans_le (hbelow n))).choose_spec
  let t : NatInjectionPrefix α := ⟨a, v, fun x h => by simp [v, h], by
    intro x hx y hy he
    obtain ⟨n, hn⟩ := hcover x hx
    obtain ⟨m, hm⟩ := hcover y hy
    have hx' := hn.trans_le (hf (le_max_left n m)).1
    have hy' := hm.trans_le (hf (le_max_right n m)).1
    exact (f (max n m)).injOn hx' hy' ((hv hx').trans (he.trans (hv hy').symm))⟩
  have hext (n : ℕ) : f n ≤ t := ⟨hbelow n, fun _ hx => hv hx⟩
  refine ⟨t, rfl, hext, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := hcover x hx
    exact Set.mem_iUnion.mpr ⟨n, x, hn, hv hn⟩
  · exact Set.iUnion_subset fun n => usedValues_mono (hext n)

private theorem fuse (a : α) (g : ℕ → NatInjectionPrefix α)
    (hmono : Monotone (cutoff ∘ g)) (hbelow : ∀ n, (g n).cutoff ≤ a)
    (hcover : ∀ x < a, ∃ n, x < (g n).cutoff)
    (hinf : ∀ n, (usedValues (g n))ᶜ.Infinite)
    (hcoh : ∀ m n, m ≤ n →
      {x | x < (g m).cutoff ∧ (g m).value x ≠ (g n).value x}.Finite) :
    ∃ t : NatInjectionPrefix α, t.cutoff = a ∧ (usedValues t)ᶜ.Infinite ∧
      ∀ n, {x | x < (g n).cutoff ∧ (g n).value x ≠ t.value x}.Finite := by
  classical
  let State (n : ℕ) := {p : NatInjectionPrefix α × Finset ℕ //
    p.1.cutoff = (g n).cutoff ∧ (usedValues p.1)ᶜ.Infinite ∧ Omits p.1 p.2 ∧
    {x | p.1.value x ≠ (g n).value x}.Finite}
  have step (n : ℕ) (p : State n) : ∃ q : State (n + 1),
      p.val.1 ≤ q.val.1 ∧ ∃ c : ℕ, c ∉ p.val.2 ∧ q.val.2 = insert c p.val.2 := by
    obtain ⟨c, hc', hcF⟩ := (p.property.2.1).exists_notMem_finset p.val.2
    have hc : c ∉ usedValues p.val.1 := hc'
    have hF : Omits p.val.1 (insert c p.val.2) := by
      intro x hx hm
      rcases Finset.mem_insert.mp hm with h | h
      · exact hc ⟨x, hx, h⟩
      · exact p.property.2.2.1 x hx h
    have hle : p.val.1.cutoff ≤ (g (n + 1)).cutoff :=
      p.property.1.trans_le (hmono (Nat.le_succ n))
    have hfin : {x | x < p.val.1.cutoff ∧ p.val.1.value x ≠ (g (n + 1)).value x}.Finite := by
      refine (p.property.2.2.2.union (hcoh n (n + 1) (Nat.le_succ n))).subset ?_
      rintro x ⟨hx, hn⟩
      by_cases h : p.val.1.value x = (g n).value x
      · exact Or.inr ⟨p.property.1 ▸ hx, fun he => hn (h.trans he)⟩
      · exact Or.inl h
    obtain ⟨r, hr, he, hri, hro, hrf⟩ := patch p.val.1 (g (n + 1)) hle hfin (hinf _) _ hF
    exact ⟨⟨(r, insert c p.val.2), hr, hri, hro, hrf⟩, he, c, hcF, rfl⟩
  let w : ∀ n, State n := Nat.rec
    ⟨(g 0, ∅), rfl, hinf 0, by simp [Omits], by simp⟩
    (fun n p => (step n p).choose)
  have hw (n : ℕ) : (w n).val.1 ≤ (w (n + 1)).val.1 ∧
      ∃ c : ℕ, c ∉ (w n).val.2 ∧ (w (n + 1)).val.2 = insert c (w n).val.2 :=
    (step n (w n)).choose_spec
  let f (n : ℕ) := (w n).val.1
  let F (n : ℕ) := (w n).val.2
  have hf : Monotone f := monotone_nat_of_le_succ fun n => (hw n).1
  have hF : Monotone F := monotone_nat_of_le_succ fun n => by
    obtain ⟨c, _, hc⟩ := (hw n).2
    change F (n + 1) = insert c (F n) at hc
    rw [hc]
    exact Finset.subset_insert _ _
  have hc (n : ℕ) : n ≤ (F n).card := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      obtain ⟨c, hn, he⟩ := (hw n).2
      change c ∉ F n at hn
      change F (n + 1) = insert c (F n) at he
      rw [he, Finset.card_insert_of_notMem hn]
      exact Nat.succ_le_succ ih
  obtain ⟨t, ht, hft, htused⟩ := glue a f hf
    (fun n => (w n).property.1.trans_le (hbelow n)) (by
      intro x hx
      obtain ⟨n, hn⟩ := hcover x hx
      exact ⟨n, (w n).property.1.symm ▸ hn⟩)
  refine ⟨t, ht, ?_, ?_⟩
  · have hav (n : ℕ) : (F n : Set ℕ) ⊆ (usedValues t)ᶜ := by
      intro c hc
      change c ∉ usedValues t
      rw [htused]
      intro hu
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hu
      let k := max n m
      have hnk : n ≤ k := le_max_left _ _
      have hmk : m ≤ k := le_max_right _ _
      obtain ⟨x, hx, e⟩ := usedValues_mono (hf hmk) hm
      have ho : Omits (f k) (F k) := (w k).property.2.2.1
      exact ho x hx (e.symm ▸ hF hnk hc)
    intro h
    have hb (n : ℕ) : (F n).card ≤ h.toFinset.card := by
      apply Finset.card_le_card
      intro c hc
      exact h.mem_toFinset.mpr (hav n hc)
    let n := h.toFinset.card + 1
    have hlarge : n ≤ h.toFinset.card := (hc n).trans (hb n)
    exact Nat.not_succ_le_self _ hlarge
  · intro n
    refine (w n).property.2.2.2.subset ?_
    rintro x ⟨hx, hn⟩
    have hx' : x < (f n).cutoff := (w n).property.1.symm ▸ hx
    exact fun he => hn (he.symm.trans ((hft n).2 hx'))

private theorem cofinal_sequence (a : α) (hc : (Iio a).Countable)
    (hne : (Iio a).Nonempty) (hstep : ∀ x < a, ∃ y < a, x < y) :
    ∃ f : ℕ → Iio a, Monotone f ∧ ∀ x < a, ∃ n, x < (f n).val := by
  obtain ⟨e, he⟩ := hc.exists_surjective hne
  let f : ℕ → Iio a := Nat.rec (e 0) (fun n z => max z (e (n + 1)))
  have hf (n : ℕ) : e n ≤ f n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right (f n) (e (n + 1))
  refine ⟨f, monotone_nat_of_le_succ (fun n => le_max_left (f n) (e (n + 1))), ?_⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hstep x hx
  obtain ⟨n, hn⟩ := he ⟨y, hy⟩
  have h' : x < (e n).val := (congrArg Subtype.val hn).symm ▸ hxy
  exact ⟨n, h'.trans_le (show (e n).val ≤ (f n).val from hf n)⟩

private theorem chooseNext (a : α) (hcount : (Iio a).Countable)
    (p : Iio a → NatInjectionPrefix α) (hp : ∀ b, (p b).cutoff = b.val)
    (hi : ∀ b, (usedValues (p b))ᶜ.Infinite)
    (hcoh : ∀ b c : Iio a, b ≤ c → {x | x < b.val ∧ (p b).value x ≠ (p c).value x}.Finite) :
    ∃ t : NatInjectionPrefix α, t.cutoff = a ∧ (usedValues t)ᶜ.Infinite ∧
      ∀ b : Iio a, {x | x < b.val ∧ (p b).value x ≠ t.value x}.Finite := by
  classical
  by_cases hne : (Iio a).Nonempty
  · by_cases hlast : ∃ b : Iio a, ∀ x < a, x ≤ b.val
    · obtain ⟨b, hb⟩ := hlast
      have hlt : (p b).cutoff < a := (hp b).symm ▸ b.property
      have hle (x : α) (hx : x < a) : x ≤ (p b).cutoff := (hp b).symm ▸ hb x hx
      obtain ⟨t, ht, hbt, hit, _⟩ := extend_one (p b) a hlt hle (hi b) ∅ (by simp [Omits])
      refine ⟨t, ht, hit, fun c => (hcoh c b (hb c.val c.property)).subset ?_⟩
      rintro x ⟨hx, hne'⟩
      have hx' : x < (p b).cutoff := hx.trans_le (hle c.val c.property)
      exact ⟨hx, fun he => hne' (he.trans (hbt.2 hx'))⟩
    · have hstep (x : α) (hx : x < a) : ∃ y < a, x < y := by
        by_contra hn
        refine hlast ⟨⟨x, hx⟩, fun y hy => ?_⟩
        exact le_of_not_gt (fun hxy => hn ⟨y, hy, hxy⟩)
      obtain ⟨f, hf, hcover⟩ := cofinal_sequence a hcount hne hstep
      let g := p ∘ f
      have hg (n : ℕ) : (g n).cutoff = (f n).val := hp _
      have hgm : Monotone (cutoff ∘ g) := by
        intro m n hmn
        change (g m).cutoff ≤ (g n).cutoff
        have hh : (f m).val ≤ (f n).val := hf hmn
        simpa only [hg] using hh
      have hgb (n : ℕ) : (g n).cutoff ≤ a := (hg n).trans_le (f n).property.le
      have hgc (x : α) (hx : x < a) : ∃ n, x < (g n).cutoff := by
        obtain ⟨n, hn⟩ := hcover x hx
        exact ⟨n, (hg n).symm ▸ hn⟩
      have hc m n (h : m ≤ n) :
          {x | x < (g m).cutoff ∧ (g m).value x ≠ (g n).value x}.Finite := by
        rw [hg]
        exact hcoh (f m) (f n) (hf h)
      obtain ⟨t, ht, hit, htf⟩ := fuse a g hgm hgb hgc (fun n => hi (f n)) hc
      refine ⟨t, ht, hit, fun b => ?_⟩
      obtain ⟨n, hbn⟩ := hcover b.val b.property
      refine ((hcoh b (f n) hbn.le).union (htf n)).subset ?_
      rintro x ⟨hx, hne'⟩
      by_cases he : (p b).value x = (g n).value x
      · exact Or.inr ⟨hx.trans_le ((hg n).symm ▸ hbn.le), fun eq => hne' (he.trans eq)⟩
      · exact Or.inl ⟨hx, he⟩
  · have he : Iio a = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    let t : NatInjectionPrefix α := ⟨a, fun _ => 0, fun _ _ => rfl, by simp [he]⟩
    refine ⟨t, rfl, ?_, fun b => (hne ⟨b.val, b.property⟩).elim⟩
    change ((fun _ : α => (0 : ℕ)) '' Iio a)ᶜ.Infinite
    simpa [he] using (Set.infinite_univ : (Set.univ : Set ℕ).Infinite)

private theorem exists_coherent_prefixes [WellFoundedLT α] (hac : ∀ a : α, (Iio a).Countable) :
    ∃ seed : α → NatInjectionPrefix α, (∀ a, (seed a).cutoff = a) ∧
      ∀ a b, a ≤ b → {x | x < a ∧ (seed a).value x ≠ (seed b).value x}.Finite := by
  classical
  let dummy (a : α) : NatInjectionPrefix α := by
    have hinj := Set.countable_iff_exists_injective.mp (hac a)
    let d := hinj.choose
    have hd : Function.Injective d := hinj.choose_spec
    refine ⟨a, fun x => if h : x < a then d ⟨x, h⟩ else 0, fun x h => by simp [h], ?_⟩
    intro x hx y hy he
    change x < a at hx
    change y < a at hy
    exact congrArg Subtype.val (hd (by simpa [hx, hy] using he))
  let Valid (a : α) (p : Iio a → NatInjectionPrefix α) :=
    (∀ b, (p b).cutoff = b.val) ∧ (∀ b, (usedValues (p b))ᶜ.Infinite) ∧
      ∀ b c : Iio a, b ≤ c → {x | x < b.val ∧ (p b).value x ≠ (p c).value x}.Finite
  let grow (a : α) (p : Iio a → NatInjectionPrefix α) : NatInjectionPrefix α :=
    if h : Valid a p then (chooseNext a (hac a) p h.1 h.2.1 h.2.2).choose else dummy a
  let seed : α → NatInjectionPrefix α := wellFounded_lt.fix (fun a ih => grow a fun b =>
    ih b.val b.property)
  have heq (a : α) : seed a = grow a (fun b => seed b.val) := wellFounded_lt.fix_eq _ a
  have hs (a : α) : (seed a).cutoff = a ∧ (usedValues (seed a))ᶜ.Infinite ∧
      ∀ b < a, {x | x < b ∧ (seed b).value x ≠ (seed a).value x}.Finite := by
    refine (wellFounded_lt (α := α)).induction (C := fun a =>
      (seed a).cutoff = a ∧ (usedValues (seed a))ᶜ.Infinite ∧
      ∀ b < a, {x | x < b ∧ (seed b).value x ≠ (seed a).value x}.Finite) a ?_
    intro a ih
    have hg : Valid a (fun b => seed b.val) := by
      refine ⟨fun b => (ih b.val b.property).1, fun b => (ih b.val b.property).2.1, ?_⟩
      intro b c hbc
      rcases hbc.lt_or_eq with h | rfl
      · exact (ih c.val c.property).2.2 b.val h
      · simp
    obtain ⟨hc, hi, hf⟩ := (chooseNext a (hac a) _ hg.1 hg.2.1 hg.2.2).choose_spec
    have hcut : (seed a).cutoff = a := by simpa only [heq a, grow, dite_eq_left hg] using hc
    have hinf : (usedValues (seed a))ᶜ.Infinite := by
      simpa only [heq a, grow, dite_eq_left hg] using hi
    refine ⟨hcut, hinf, fun b hb => ?_⟩
    simpa only [heq a, grow, dite_eq_left hg] using hf ⟨b, hb⟩
  refine ⟨seed, fun a => (hs a).1, fun a b hab => ?_⟩
  rcases hab.lt_or_eq with h | rfl
  · exact (hs b).2.2 a h
  · simp

end NatInjectionPrefix

open Cardinal Ordinal in
/-- There exists an Aronszajn tree: a tree of height `ω₁` with countable levels and no
uncountable chain. Its nodes are finite modifications of a coherent sequence of injections
from countable initial segments into `ℕ`, and its order is extension. -/
theorem exists_aronszajn_tree :
    ∃ (T : Type u) (po : PartialOrder T) (wf : @WellFoundedLT T po.toLT),
      @IsAronszajnTree T po wf := by
  obtain ⟨seed, hs, hcoh⟩ := NatInjectionPrefix.exists_coherent_prefixes
    NatInjectionPrefix.countable_omega_one_initial_segment
  exact NatInjectionPrefix.exists_aronszajn_tree_of_coherent_prefixes seed hs hcoh

end MetaMathlibExt

end
