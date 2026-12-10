/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Regular
public import MathlibExt.SetTheory.InfinitaryCombinatorics.DeltaSystem
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.Order.Bounds.OrderIso
import MathlibExt.SetTheory.Cardinal.Cofinality.StationaryFixedCofinality


/-!
# The Δ-system lemma for families of small sets

## Main results

* `MathlibExt.SetTheory.DeltaSystemWanted.exists_deltaSystem_of_isRegular_of_small_subsets`:
  if `ℵ₀ ≤ κ < μ`, `μ` is regular, and every ordinal below `μ.ord` has fewer than `μ`
  subsets of size less than `κ`, every family of at least `μ` sets of size less than `κ`
  contains a Δ-system of size exactly `μ`.

The private lemma `MathlibExt.SetTheory.DeltaSystemWanted.stationary_toType` transports
stationarity to an ordinal's small representative. The private lemma
`MathlibExt.SetTheory.DeltaSystemWanted.indexed_delta` proves the uniformly bounded indexed case.

The proof first obtains a uniform size bound below a regular cardinal at most `κ`.
Pressing down bounds intersections with the unions of earlier members, and the hypothesis
on small subsets and the regular-cardinal pigeonhole principle give a common root.

## References

* J. D. Monk, *Notes on Set Theory*, July 22, 2024, Chapter 24, Theorem 24.3
  and its proof; Theorem 24.4 gives the indexed form,
  <https://euclid.colorado.edu/~monkd/full.pdf>.
-/

@[expose] public section

open Cardinal Set

namespace MathlibExt.SetTheory.DeltaSystemWanted

universe u

private theorem stationary_toType {δ : Ordinal.{u}} {S : Set (Iio δ)}
    (hS : IsStationary S) : IsStationary {i : δ.ToType | i.toOrd ∈ S} := by
  intro C hC
  let e : Iio δ ≃o δ.ToType := Ordinal.ToType.mk
  have hpre : IsClub (e ⁻¹' C) := by
    refine ⟨?_, ?_⟩
    · intro t ht ht₀ _ x hx
      exact hC.isLUB_mem (by rintro _ ⟨y, hy, rfl⟩; exact ht hy)
        (ht₀.image e) (e.isLUB_image'.mpr hx)
    · intro x
      obtain ⟨y, hy, hxy⟩ := hC.isCofinal (e x)
      exact ⟨e.symm y, by simpa using hy, by simpa using e.symm.monotone hxy⟩
  obtain ⟨x, hx, hxC⟩ := hS hpre
  exact ⟨e x, by simpa [e] using hx, hxC⟩

private theorem indexed_delta {α : Type u} {κ μ ρ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hκμ : κ < μ) (hreg : μ.IsRegular)
    (hsubsets : ∀ β : Ordinal.{u}, β < μ.ord →
      #{s : Set β.ToType | #s < κ} < μ)
    (hρ : ρ.IsRegular) (hρκ : ρ ≤ κ)
    (f : μ.ord.ToType → Set α) (hf : ∀ i, #(f i) < ρ) :
    ∃ B : Set μ.ord.ToType, #B = μ ∧
      ∃ r : Set α, B.Pairwise fun i j => f i ∩ f j = r := by
  classical
  let I := μ.ord.ToType
  let : IsRegularCardinalOrder I := ⟨by
    simp only [I, Ordinal.type_toType, Ordinal.cof_toType, hreg.cof_ord, le_refl]⟩
  have hcof : Order.cof I = μ := by rw [Ordinal.cof_toType, hreg.cof_ord]
  have hcof₀ : Order.cof I ≠ ℵ₀ := by rw [hcof]; exact (hκ.trans_lt hκμ).ne'
  let U (i : I) : Set α := ⋃ j ∈ Iio i, f j
  have hU : ∀ i, #(U i) < μ := by
    intro i
    apply (card_biUnion_lt_iff_forall_of_isRegular hreg ?_).mpr
    · intro j _
      exact (hf j).trans_le (hρκ.trans hκμ.le)
    · simpa only [I, Cardinal.mk_ord_toType] using
        mk_Iio_lt i (by simp only [I, Cardinal.mk_ord_toType, Ordinal.type_toType])
  have hmem : ∀ {i j : I}, i < j → f i ⊆ U j := by
    intro i j hij x hx
    exact mem_iUnion_of_mem i (mem_iUnion_of_mem hij hx)
  let S : Set I := {i | i.toOrd.val.cof = ρ}
  have hS : IsStationary S := stationary_toType
    (Ordinal.isStationary_setOfPred_cof_eq hρ (by rw [hreg.cof_ord]; exact hρκ.trans_lt hκμ))
  have hbound : ∀ i ∈ S, ∃ b : I, b < i ∧ f i ∩ U i ⊆ U b := by
    intro i hi
    let T := f i ∩ U i
    have hT : #T < i.toOrd.val.cof := by
      rw [show i.toOrd.val.cof = ρ from hi]
      exact (mk_le_mk_of_subset inter_subset_left).trans_lt (hf i)
    have hx : ∀ x : T, ∃ j : I, j < i ∧ x.val ∈ f j := by
      intro x
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp x.property.2
      exact ⟨j, hj, hxj⟩
    choose j hj hxj using hx
    let o := ⨆ x : T, (j x).toOrd.val + 1
    have ho : o < i.toOrd.val := Ordinal.iSup_add_one_lt_of_lt_cof hT
      (fun x => Ordinal.ToType.mk.symm.strictMono (hj x))
    let b : I := Ordinal.ToType.mk ⟨o, ho.trans i.toOrd.property⟩
    refine ⟨b, ?_, ?_⟩
    · apply Ordinal.ToType.mk.symm.lt_iff_lt.mp
      change b.toOrd.val < i.toOrd.val
      simpa [b] using ho
    · intro x hxT
      have hjb : j ⟨x, hxT⟩ < b := by
        apply Ordinal.ToType.mk.symm.lt_iff_lt.mp
        change (j ⟨x, hxT⟩).toOrd.val < b.toOrd.val
        simpa only [b, OrderIso.symm_apply_apply] using (lt_add_one _).trans_le
          (Ordinal.le_iSup (fun y : T => (j y).toOrd.val + 1) ⟨x, hxT⟩)
      exact hmem hjb (hxj ⟨x, hxT⟩)
  let g (i : I) : I := if hi : i ∈ S then (hbound i hi).choose
    else Ordinal.ToType.mk ⟨0, hreg.ord_pos⟩
  have hg : ∀ i ∈ S, g i < i := by
    intro i hi
    simpa only [g, dite_eq_left hi] using (hbound i hi).choose_spec.1
  obtain ⟨b, hb⟩ := exists_isStationary_preimage_singleton hcof₀ hS hg
  let D : Set I := S ∩ g ⁻¹' {b}
  have hD : μ ≤ #D := by rw [← hcof]; exact Order.cof_le hb.isCofinal
  have hDb : ∀ i ∈ D, b < i ∧ f i ∩ U i ⊆ U b := by
    intro i hi
    have hgi : g i = b := hi.2
    have hh := (hbound i hi.1).choose_spec
    simpa only [← hgi, g, dite_eq_left hi.1] using hh
  let β := (#(U b)).ord
  have hβ : β < μ.ord := Cardinal.ord_lt_ord.mpr (hU b)
  obtain ⟨e⟩ : Nonempty (β.ToType ≃ U b) := Cardinal.eq.mp (by simp [β])
  let q (i : D) : {s : Set β.ToType | #s < κ} :=
    ⟨(fun x : β.ToType => (e x).val) ⁻¹' f i.val,
      (mk_preimage_of_injective _ _ (Subtype.val_injective.comp e.injective)).trans_lt
        ((hf i.val).trans_le hρκ)⟩
  obtain ⟨v, B, hBD, hB, hq⟩ := infinite_pigeonhole_set q μ hD hreg.aleph0_le
    (by rw [hreg.cof_ord]; exact hsubsets β hβ)
  have hBcard : #B = μ := hB.antisymm' (by
    simpa only [I, Cardinal.mk_ord_toType] using
      (mk_le_of_injective (Subtype.val_injective : Function.Injective (Subtype.val : B → I))))
  let r : Set α := (fun x : β.ToType => (e x).val) '' v.val
  have hroot : ∀ i ∈ B, f i ∩ U b = r := by
    intro i hi
    have hqi := congrArg Subtype.val (hq hi)
    ext x
    constructor
    · intro hx
      let y := e.symm ⟨x, hx.2⟩
      refine ⟨y, ?_, ?_⟩
      · rw [← hqi]
        change (e y).val ∈ f i
        simpa [y] using hx.1
      · simp [y]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨?_, (e y).property⟩
      change y ∈ (q ⟨i, hBD hi⟩).val
      rw [hqi]
      exact hy
  refine ⟨B, hBcard, r, ?_⟩
  have hp : ∀ i ∈ B, ∀ j ∈ B, i < j → f i ∩ f j = r := by
    intro i hi j hj hij
    apply Subset.antisymm
    · intro x hx
      have hxu : x ∈ U b := (hDb j (hBD hj)).2 ⟨hx.2, hmem hij hx.1⟩
      rw [← hroot i hi]
      exact ⟨hx.1, hxu⟩
    · intro x hx
      exact ⟨((hroot i hi).symm ▸ hx).1, ((hroot j hj).symm ▸ hx).1⟩
  intro i hi j hj hij
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact hp i hi j hj hij
  · rw [inter_comm]; exact hp j hj i hi hji

/-- Let `ℵ₀ ≤ κ < μ`, with `μ` regular, and suppose that for every ordinal `β < μ.ord`
there are fewer than `μ` subsets of `β.ToType` of cardinality less than `κ`. Every family
of at least `μ` sets, each of cardinality less than `κ`, contains a Δ-system of size
exactly `μ` with some root.

Source: J. D. Monk, *Notes on Set Theory*, July 22, 2024, Chapter 24, Theorem 24.3
and its proof; Theorem 24.4 gives the indexed form,
<https://euclid.colorado.edu/~monkd/full.pdf>. -/
public theorem exists_deltaSystem_of_isRegular_of_small_subsets
    {α : Type u} {κ μ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hκμ : κ < μ)
    (hreg : μ.IsRegular)
    (hsubsets : ∀ β : Ordinal.{u}, β < μ.ord →
      #{s : Set β.ToType | #s < κ} < μ)
    (A : Set (Set α)) (hsmall : ∀ s ∈ A, #s < κ) (hsize : μ ≤ #A) :
    ∃ B ⊆ A, #B = μ ∧ ∃ r : Set α, MetaMathlibExt.IsDeltaSystem B r := by
  classical
  let sizeIdx (s : A) : κ.ord.ToType :=
    Ordinal.ToType.mk ⟨(#s.val).ord, Cardinal.ord_lt_ord.mpr (hsmall s.val s.property)⟩
  obtain ⟨v, D, hDA, hD, hv⟩ := infinite_pigeonhole_set sizeIdx μ hsize hreg.aleph0_le
    (by rw [Cardinal.mk_ord_toType, hreg.cof_ord]; exact hκμ)
  let ν := v.toOrd.val.card
  have hνκ : ν < κ := Cardinal.lt_ord.mp v.toOrd.property
  have hν : ∀ s ∈ D, #s = ν := by
    intro s hs
    simpa [sizeIdx, ν] using congrArg (fun x : κ.ord.ToType => x.toOrd.val.card) (hv hs)
  obtain ⟨ρ, hρ, hνρ, hρκ⟩ : ∃ ρ : Cardinal.{u}, ρ.IsRegular ∧ ν < ρ ∧ ρ ≤ κ := by
    by_cases hn : ν < ℵ₀
    · exact ⟨ℵ₀, isRegular_aleph0, hn, hκ⟩
    · exact ⟨Order.succ ν, isRegular_succ (le_of_not_gt hn), Order.lt_succ ν,
        Order.succ_le_of_lt hνκ⟩
  obtain ⟨e⟩ : Nonempty (μ.ord.ToType ↪ D) :=
    (Cardinal.le_def _ _).mp (by simpa only [Cardinal.mk_ord_toType] using hD)
  let f (i : μ.ord.ToType) : Set α := (e i).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  obtain ⟨B, hB, r, hr⟩ := indexed_delta hκ hκμ hreg hsubsets hρ hρκ f
    (fun i => by change #(e i).val < ρ; rw [hν _ (e i).property]; exact hνρ)
  refine ⟨f '' B, ?_, (mk_image_eq hf).trans hB, r, ?_⟩
  · rintro _ ⟨i, _, rfl⟩
    exact hDA (e i).property
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hij
    exact hr hi hj (fun h => hij (congrArg f h))

end MathlibExt.SetTheory.DeltaSystemWanted

end
