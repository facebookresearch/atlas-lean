/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.TDA.PersistenceModule
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import MathlibExt.Topology.TDA.PersistenceIntervalLimit
import MathlibExt.Topology.TDA.PersistenceIntervalCopies
import MathlibExt.Order.Interval.CutPairs
import MathlibExt.LinearAlgebra.SubspaceSections
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import Mathlib.RingTheory.Artinian.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Projection

/-!
# Interval decomposition of real-indexed persistence modules

Every pointwise finite-dimensional persistence module over the real line is a direct sum of
interval modules. The proof uses the cut image and kernel filtrations to detect the summands
in each fibre. Representatives for each interval are chosen in the inverse limit, which
makes the summands compatible with every transition map. The fibrewise internal direct sums
then assemble to the categorical coproduct, indexed by intervals and their basis vectors.

## References

* W. Crawley-Boevey, *Decomposition of pointwise finite-dimensional persistence modules*,
  Journal of Algebra and Its Applications 14 (2015), article 1550066,
  [author's version, arXiv:1210.0819v3](https://arxiv.org/pdf/1210.0819v3), Theorem 1.1, p. 1;
  §§2–7, pp. 2–7 (proof via the chain-condition version, Theorem 1.2).
-/

public section

open CategoryTheory Limits Set Function Module
open MathlibExt.Topology.TDA.PersistenceCut MathlibExt.Topology.TDA.PersistenceInterval
open Submodule.Section

noncomputable section

namespace MathlibExt.Topology.TDA.RealDecomposition

universe u

variable {k : Type u} [Field k] (V : ℝ ⥤ ModuleCat.{u} k)

private abbrev tr {s t : ℝ} (h : s ≤ t) := (V.map (homOfLE h)).hom

private lemma tr_comp {s t r : ℝ} (h : s ≤ t) (h' : t ≤ r) :
    (tr V h').comp (tr V h) = tr V (h.trans h') := by
  change (V.map (homOfLE h) ≫ V.map (homOfLE h')).hom = _
  rw [← V.map_comp]
  rfl

private lemma im_le {s r t : ℝ} (h : s ≤ r) (h' : r ≤ t) :
    (tr V (h.trans h')).range ≤ (tr V h').range := by
  rw [← tr_comp V h h']
  exact LinearMap.range_comp_le_range ..

private lemma ker_le {s r t : ℝ} (h : s ≤ r) (h' : r ≤ t) :
    (tr V h).ker ≤ (tr V (h.trans h')).ker := by
  rw [← tr_comp V h h']
  exact LinearMap.ker_le_ker_comp ..

/-! ### The image and kernel cuts cover the fibre (Lemma 7.1) -/

private abbrev imS (t : ℝ) (c : {c : LowerSet ℝ // t ∉ c}) : Submodule.Section k (V.obj t) :=
  ⟨(imageMinus V c.val ⟨t, c.2⟩, imagePlus V c.val ⟨t, c.2⟩), imageMinus_le_imagePlus ..⟩

private abbrev kerS (t : ℝ) (c : {c : LowerSet ℝ // t ∈ c}) : Submodule.Section k (V.obj t) :=
  ⟨(kernelMinus V c.val ⟨t, c.2⟩, kernelPlus V c.val ⟨t, c.2⟩), kernelMinus_le_kernelPlus ..⟩

private lemma im_separated (t : ℝ) : Separated (imS V t) := by
  intro c d hne
  wlog h : c.val < d.val generalizing c d
  · have hdc := lt_of_le_of_ne (le_of_not_gt h) (fun he ↦ hne (Subtype.ext he.symm))
    exact (this hne.symm hdc).symm
  obtain ⟨s, hs, hsc⟩ := Set.nonempty_of_not_subset (show ¬(d.val : Set ℝ) ⊆ c.val from h.not_ge)
  have hst : s ≤ t := le_of_not_ge (fun hts ↦ d.2 (d.val.lower hts hs))
  exact Or.inl ((iInf_le _ (⟨s, hsc, hst⟩ : {s : ℝ // s ∉ c.val ∧ s ≤ t})).trans
    (le_iSup (fun r : d.val ↦ (tr V (show r.val ≤ t from le_of_not_ge
      (fun hh ↦ d.2 (d.val.lower hh r.2)))).range) ⟨s, hs⟩))

private lemma ker_separated (t : ℝ) : Separated (kerS V t) := by
  intro c d hne
  wlog h : c.val < d.val generalizing c d
  · have hdc := lt_of_le_of_ne (le_of_not_gt h) (fun he ↦ hne (Subtype.ext he.symm))
    exact (this hne.symm hdc).symm
  obtain ⟨s, hs, hsc⟩ := Set.nonempty_of_not_subset (show ¬(d.val : Set ℝ) ⊆ c.val from h.not_ge)
  have hts : t ≤ s := le_of_not_ge (fun hst ↦ hsc (c.val.lower hst c.2))
  exact Or.inl ((iInf_le _ (⟨s, hsc⟩ : {s : ℝ // s ∉ c.val})).trans
    (le_iSup (fun r : {r : ℝ // r ∈ d.val ∧ t ≤ r} ↦ (tr V r.2.2).ker) ⟨s, hs, hts⟩))

variable (hV : ∀ t, FiniteDimensional k (V.obj t))

include hV in
private lemma im_strong (t : ℝ) : StronglyCovers (imS V t) := by
  intro Y Z hZY
  -- Keep exactly the incoming images whose intersection with Z stays inside Y.
  let c : LowerSet ℝ := ⟨{s | ∃ h : s ≤ t, (tr V h).range ⊓ Z ≤ Y}, by
    intro a b hab ⟨h, ha⟩
    exact ⟨hab.trans h, (inf_le_inf_right Z (im_le V hab h)).trans ha⟩⟩
  have ht : t ∉ c := by
    rintro ⟨h, hh⟩
    change (V.map (𝟙 t)).hom.range ⊓ Z ≤ Y at hh
    exact hZY (by simpa using hh)
  let ct : {c : LowerSet ℝ // t ∉ c} := ⟨c, ht⟩
  refine ⟨ct, ?_⟩
  have low : (imS V t ct).fst ⊓ Z ≤ Y := by
    have hmono : Monotone (fun r : c ↦ (tr V (show r.val ≤ t from r.2.choose)).range) :=
      fun a b hab ↦ im_le V hab b.2.choose
    exact hmono.directed_le.iSup_inf_eq.le.trans (iSup_le fun s ↦ s.2.choose_spec)
  have := hV t
  obtain ⟨s, hsc, hst, he⟩ := exists_imagePlus_eq_range V c ⟨t, ht⟩ (.of_wellFoundedLT _)
  intro heq
  have hh : (imS V t ct).snd ⊓ Z ≤ Y := by
    rw [sup_eq_left.mpr low] at heq
    exact le_sup_right.trans heq.ge
  apply hsc
  exact ⟨hst, by simpa only [imS, ct, he] using hh⟩

include hV in
private lemma ker_strong (t : ℝ) : StronglyCovers (kerS V t) := by
  intro Y Z hZY
  -- Every index below t is on the lower side. The upper side may be empty.
  let c : LowerSet ℝ := ⟨{r | ∀ h : t ≤ r, (tr V h).ker ⊓ Z ≤ Y}, by
    intro a b hab ha htb
    exact (inf_le_inf_right Z (ker_le V htb hab)).trans (ha (htb.trans hab))⟩
  have ht : t ∈ c := by
    intro h
    change (V.map (𝟙 t)).hom.ker ⊓ Z ≤ Y
    simp
  let ct : {c : LowerSet ℝ // t ∈ c} := ⟨c, ht⟩
  refine ⟨ct, ?_⟩
  have low : (kerS V t ct).fst ⊓ Z ≤ Y := by
    have hmono : Monotone (fun r : {r : ℝ // r ∈ c ∧ t ≤ r} ↦ (tr V r.2.2).ker) :=
      fun a b hab ↦ ker_le V a.2.2 hab
    exact hmono.directed_le.iSup_inf_eq.le.trans (iSup_le fun s ↦ s.2.1 s.2.2)
  intro heq
  rw [sup_eq_left.mpr low] at heq
  have hh : (kerS V t ct).snd ⊓ Z ≤ Y := le_sup_right.trans heq.ge
  by_cases hn : ((c : Set ℝ)ᶜ).Nonempty
  · have := hV t
    obtain ⟨s, hsc, hts, he⟩ := exists_kernelPlus_eq_ker V c ⟨t, ht⟩ hn (.of_wellFoundedLT _)
    apply hsc
    intro h
    simpa only [kerS, ct, he] using hh
  · have : IsEmpty {r : ℝ // r ∉ c} := ⟨fun r ↦ hn ⟨r.val, r.2⟩⟩
    apply hZY
    simpa [kerS, ct, kernelPlus] using hh

/-! ### Splitting an interval subquotient (Lemmas 5.1 and 5.2) -/

section Pieces

variable (l u : LowerSet ℝ)

-- A linear lift of the global quotient serves for *every* point of the interval.
private abbrev Q := upperLimit V l u ⧸ lowerLimit V l u

private def rep : Q V l u →ₗ[k] upperLimit V l u :=
  let N := lowerLimit V l u
  let C := N.exists_isCompl.choose
  C.subtype.comp (N.quotientEquivOfIsCompl C N.exists_isCompl.choose_spec).toLinearMap

private lemma mk_rep (z : Q V l u) : Submodule.Quotient.mk (rep V l u z) = z :=
  Submodule.mk_quotientEquivOfIsCompl_apply (lowerLimit V l u).exists_isCompl.choose_spec z

private abbrev ev (t : {r : ℝ // r ∉ l ∧ r ∈ u}) := (upperEval V l u t).comp (rep V l u)

private abbrev gen (t : {r : ℝ // r ∉ l ∧ r ∈ u}) := (plus V l u t).subtype.comp (ev V l u t)

private abbrev fibreIso (t : {r : ℝ // r ∉ l ∧ r ∈ u}) := limitGradedEquiv V l u
  (fun r ↦ by have := hV r.val; exact .of_wellFoundedLT _) t

private lemma fibreIso_apply (t : {r : ℝ // r ∉ l ∧ r ∈ u}) (z : Q V l u) :
    fibreIso V hV l u t z = Submodule.Quotient.mk (ev V l u t z) := by
  calc
    _ = fibreIso V hV l u t (Submodule.Quotient.mk (rep V l u z)) := by rw [mk_rep]
    _ = _ := limitGradedEquiv_mk V l u _ t _

private lemma gen_compat (s t : {r : ℝ // r ∉ l ∧ r ∈ u}) (h : s.val ≤ t.val) (z : Q V l u) :
    tr V h (gen V l u s z) = gen V l u t z := (rep V l u z).2.1 (homOfLE h)

include hV in
private lemma gen_injective (t : {r : ℝ // r ∉ l ∧ r ∈ u}) : Injective (gen V l u t) := by
  intro z w h
  apply (fibreIso V hV l u t).injective
  rw [fibreIso_apply, fibreIso_apply]
  exact congrArg Submodule.Quotient.mk (Subtype.ext h)

-- Extend the evaluated complement by zero outside its interval.
private def piece (t : ℝ) : Submodule k (V.obj t) :=
  open scoped Classical in if h : t ∉ l ∧ t ∈ u then (gen V l u ⟨t, h⟩).range else ⊥

private lemma piece_in (t : {r : ℝ // r ∉ l ∧ r ∈ u}) :
    piece V l u t.val = (gen V l u t).range := by simp [piece, t.2]

private lemma piece_out (t : ℝ) (h : ¬ (t ∉ l ∧ t ∈ u)) : piece V l u t = ⊥ := by simp [piece, h]

private lemma mem_piece_map {s t : ℝ} (hst : s ≤ t) (a : V.obj s) (ha : a ∈ piece V l u s) :
    tr V hst a ∈ piece V l u t := by
  by_cases hs : s ∉ l ∧ s ∈ u
  · rw [piece_in V l u ⟨s, hs⟩] at ha
    obtain ⟨z, rfl⟩ := ha
    by_cases ht : t ∉ l ∧ t ∈ u
    · rw [piece_in V l u ⟨t, ht⟩]
      exact ⟨z, (gen_compat V l u ⟨s, hs⟩ ⟨t, ht⟩ hst z).symm⟩
    · -- A map leaving the interval kills the upper interval subspace.
      have htu : t ∉ u := fun hu ↦ ht ⟨fun hl ↦ hs.1 (l.lower hst hl), hu⟩
      have hk := (ev V l u ⟨s, hs⟩ z).2.2
      have hzero : tr V hst (gen V l u ⟨s, hs⟩ z) = 0 :=
        (Submodule.mem_iInf _).mp hk (⟨t, htu⟩ : {r : ℝ // r ∉ u})
      rw [hzero]
      exact Submodule.zero_mem _
  · rw [piece_out V l u _ hs] at ha
    rw [show a = 0 from ha, map_zero]
    exact Submodule.zero_mem _

include hV in
private lemma piece_complement (t : {r : ℝ // r ∉ l ∧ r ∈ u}) :
    Disjoint (piece V l u t.val) (minus V l u t) ∧
      piece V l u t.val ⊔ minus V l u t = plus V l u t := by
  rw [piece_in]
  constructor
  · apply Submodule.disjoint_def.mpr
    rintro x ⟨z, rfl⟩ hx
    have he : fibreIso V hV l u t z = 0 := by
      rw [fibreIso_apply]
      exact (Submodule.Quotient.mk_eq_zero _).mpr hx
    rw [(map_eq_zero_iff _ (fibreIso V hV l u t).injective).mp he, map_zero]
  · apply le_antisymm (sup_le (by rintro _ ⟨z, rfl⟩; exact (ev V l u t z).2) (minus_le_plus ..))
    intro x hx
    let xx : plus V l u t := ⟨x, hx⟩
    obtain ⟨z, hz⟩ := (fibreIso V hV l u t).surjective (Submodule.Quotient.mk xx)
    rw [fibreIso_apply] at hz
    have hd := (Submodule.Quotient.eq _).mp hz.symm
    exact Submodule.mem_sup.mpr ⟨_, ⟨z, rfl⟩, _, hd, add_sub_cancel ..⟩

end Pieces

/-! ### The direct sum in each fibre (proof of Theorem 1.2) -/

-- Pass from the complement in the interval subquotient to the refined section.
private lemma refine_complement {M : Type*} [AddCommGroup M] [Module k M]
    (f g : Submodule.Section k M) (W : Submodule k M)
    (hd : Disjoint W ((f.fst ⊓ g.snd) ⊔ (f.snd ⊓ g.fst)))
    (he : W ⊔ ((f.fst ⊓ g.snd) ⊔ (f.snd ⊓ g.fst)) = f.snd ⊓ g.snd) :
    Disjoint W (f.refineBy g).fst ∧ W ⊔ (f.refineBy g).fst = (f.refineBy g).snd := by
  have hw : W ≤ f.snd ⊓ g.snd := he ▸ le_sup_left
  constructor
  · apply Submodule.disjoint_def.mpr
    intro x hx hx'
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx'
    have ha' : a ∈ g.snd := by simpa using g.snd.sub_mem (hw hx).2 (g.fst_le_snd hb.1)
    exact Submodule.disjoint_def.mp hd _ hx <| Submodule.mem_sup.mpr
      ⟨a, ⟨ha, ha'⟩, b, ⟨hb.2, hb.1⟩, rfl⟩
  · change W ⊔ (f.fst ⊔ (g.fst ⊓ f.snd)) = f.fst ⊔ (g.snd ⊓ f.snd)
    rw [inf_comm g.snd, ← he, inf_comm g.fst]
    have hn : f.fst ⊓ g.snd ≤ f.fst := inf_le_left
    calc W ⊔ (f.fst ⊔ (f.snd ⊓ g.fst)) =
        W ⊔ ((f.fst ⊔ (f.fst ⊓ g.snd)) ⊔ (f.snd ⊓ g.fst)) := by rw [sup_eq_left.mpr hn]
      _ = _ := by ac_rfl

private abbrev Cuts := {p : LowerSet ℝ × LowerSet ℝ // p.1 < p.2}

private abbrev cutsAt (t : ℝ) := {c : LowerSet ℝ // t ∉ c} × {c : LowerSet ℝ // t ∈ c}

private def allCuts (t : ℝ) (z : cutsAt t) : Cuts :=
  ⟨(z.1.val, z.2.val), lt_of_not_ge fun h ↦ z.1.2 (h z.2.2)⟩

private abbrev part (j : Cuts) (t : ℝ) := piece V j.val.1 j.val.2 t

include hV in
private lemma sum_parts (t : ℝ) [DecidableEq Cuts] :
    DirectSum.IsInternal (fun j : Cuts ↦ part V j t) := by
  classical
  let p := fun z : cutsAt t ↦ part V (allCuts t z) t
  have hcov : Covers (imS V t) := by
    intro Y hY
    obtain ⟨i, hi⟩ := im_strong V hV t Y ⊤ (fun h ↦ hY (top_unique h))
    exact ⟨i, by simpa using hi⟩
  obtain ⟨hs, hc⟩ := separated_covers_refinement (imS V t) (kerS V t) (im_separated ..)
    hcov (ker_separated ..) (ker_strong V hV t)
  have hsplit (z : cutsAt t) :=
    refine_complement (imS V t z.1) (kerS V t z.2) (p z)
      (piece_complement V hV z.1.val z.2.val ⟨t, z.1.2, z.2.2⟩).1
      (piece_complement V hV z.1.val z.2.val ⟨t, z.1.2, z.2.2⟩).2
  have hp := isInternal_of_separated_covers _ hs hc p (fun z ↦ (hsplit z).1) (fun z ↦ (hsplit z).2)
  -- Only the indices whose intervals contain t contribute a nonzero space.
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · apply iSupIndep_ne_bot.mp
    let idx (j : {j : Cuts // part V j t ≠ ⊥}) : cutsAt t := by
      have hin : t ∉ j.val.val.1 ∧ t ∈ j.val.val.2 := by
        by_contra h
        exact j.2 (piece_out V _ _ _ h)
      exact (⟨j.val.val.1, hin.1⟩, ⟨j.val.val.2, hin.2⟩)
    have hinj : Injective idx := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext (congrArg (fun z : cutsAt t ↦ z.1.val) hab)
        (congrArg (fun z : cutsAt t ↦ z.2.val) hab)
    exact hp.submodule_iSupIndep.comp hinj
  · apply top_unique
    rw [← hp.submodule_iSup_eq_top]
    exact iSup_le fun z ↦ le_iSup (fun j : Cuts ↦ part V j t) (allCuts t z)

/-! ### Assembly into a coproduct of functors -/

private def pieceSystem (j : Cuts) : ℝ ⥤ ModuleCat.{u} k where
  obj t := ModuleCat.of k (part V j t)
  map {s t} f := ModuleCat.ofHom <| ((tr V (leOfHom f)).comp (part V j s).subtype).codRestrict _
    (fun a ↦ mem_piece_map V _ _ (leOfHom f) a.val a.2)
  map_id t := by
    apply ModuleCat.hom_ext
    ext a : 1
    apply Subtype.ext
    change (V.map (𝟙 t)).hom a.val = a.val
    simp
  map_comp {s t r} f g := by
    apply ModuleCat.hom_ext
    ext a : 1
    apply Subtype.ext
    exact (congrArg (fun z : V.obj s →ₗ[k] V.obj r ↦ z a.val)
      (tr_comp V (leOfHom f) (leOfHom g))).symm

private def pieceIncl (j : Cuts) : pieceSystem V j ⟶ V where
  app t := ModuleCat.ofHom (part V j t).subtype
  naturality _ _ _ := rfl

include hV in
private def isoParts : V ≅ ∐ (pieceSystem V) := by
  classical
  let a := Sigma.desc (pieceIncl V)
  have : ∀ t, IsIso (a.app t) := by
    intro t
    let P := fun j : Cuts ↦ part V j t
    let F := fun j : Cuts ↦ (pieceSystem V j).obj t
    -- Evaluation preserves coproducts, and the canonical sum of these subspaces is bijective.
    let addIso : ModuleCat.of k (DirectSum Cuts (fun i ↦ (F i : Type u))) ≅ V.obj t :=
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap P) (sum_parts V hV t)).toModuleIso
    let e := sigmaObjIso (pieceSystem V) t ≪≫ ModuleCat.coprodIsoDirectSum F ≪≫ addIso
    have he : a.app t = e.hom := by
      apply colimit_obj_ext (H := Discrete.functor (pieceSystem V))
      rintro ⟨j⟩
      change (Sigma.ι (pieceSystem V) j).app t ≫ a.app t =
        (Sigma.ι (pieceSystem V) j).app t ≫ (sigmaObjIso (pieceSystem V) t).hom ≫
          (ModuleCat.coprodIsoDirectSum F).hom ≫ addIso.hom
      rw [ι_comp_sigmaObjIso_hom_assoc]
      change (Sigma.ι (pieceSystem V) j ≫ a).app t =
        Sigma.ι F j ≫ (ModuleCat.coprodIsoDirectSum F).hom ≫ _
      erw [← Category.assoc, ModuleCat.ι_coprodIsoDirectSum_hom F j]
      change (Sigma.ι (pieceSystem V) j ≫ Sigma.desc (pieceIncl V)).app t = _
      rw [Sigma.ι_comp_desc]
      apply ModuleCat.hom_ext
      ext x : 1
      exact (DirectSum.coeLinearMap_of P j x).symm
    rw [he]
    infer_instance
  have := NatIso.isIso_of_isIso_app a
  exact (asIso a).symm

private abbrev bar (j : Cuts) := ((OrdConnected.nonemptyEquivCutPair ℝ).symm j).val

private lemma mem_bar (j : Cuts) (t : ℝ) : t ∈ bar j ↔ t ∉ j.val.1 ∧ t ∈ j.val.2 := and_comm

include hV in
private lemma pieceSystem_iso_map (j : Cuts) (s t : bar j) (h : s.val ≤ t.val) :
    IsIso ((pieceSystem V j).map (homOfLE h)) := by
  let s' : {r : ℝ // r ∉ j.val.1 ∧ r ∈ j.val.2} := ⟨s.val, (mem_bar j _).mp s.2⟩
  let t' : {r : ℝ // r ∉ j.val.1 ∧ r ∈ j.val.2} := ⟨t.val, (mem_bar j _).mp t.2⟩
  let m : part V j s.val →ₗ[k] part V j t.val := ((pieceSystem V j).map (homOfLE h)).hom
  have hm (a : part V j s.val) : (m a : V.obj t.val) = tr V h a.val := rfl
  have hg (r : {v : ℝ // v ∉ j.val.1 ∧ v ∈ j.val.2}) (a : part V j r.val) :
      ∃ z, gen V _ _ r z = a.val := (piece_in V _ _ r).le a.2
  have hbij : Bijective m := by
    constructor
    · intro a b hab
      obtain ⟨z, hz⟩ := hg s' a
      obtain ⟨w, hw⟩ := hg s' b
      have eq : gen V _ _ t' z = gen V _ _ t' w := by
        rw [← gen_compat V _ _ s' t' h, ← gen_compat V _ _ s' t' h, hz, hw, ← hm, ← hm, hab]
      exact Subtype.ext (hz.symm.trans ((gen_injective V hV _ _ t' eq) ▸ hw))
    · intro a
      obtain ⟨z, hz⟩ := hg t' a
      refine ⟨⟨_, (piece_in V _ _ s').ge ⟨z, rfl⟩⟩, Subtype.ext ?_⟩
      exact (gen_compat V _ _ s' t' h z).trans hz
  exact (show IsIso (LinearEquiv.ofBijective m hbij).toModuleIso.hom from inferInstance)

end MathlibExt.Topology.TDA.RealDecomposition

namespace MathlibExt.Topology.PersistenceModuleWanted

universe u

open MathlibExt.Topology.TDA MathlibExt.Topology.TDA.RealDecomposition

/-- **Crawley-Boevey's decomposition theorem.** Let $k$ be a field and $V$ a persistence module
indexed by the real line: each $t$ has a vector space $V_t$ and the linear maps $V_s\to V_t$
for $s\le t$ respect identities and composition. If every $V_t$ is finite-dimensional, there is
a family of nonempty intervals $(I_i)_{i\in B}$ and an isomorphism of persistence modules

$$
V\cong\bigoplus_{i\in B} k_{I_i}.
$$

An interval here is any nonempty subset containing every point between two of its points;
it may be open, closed, half-open or unbounded. The module $k_I$ has fibre $k$ on $I$ and zero
off $I$, with identity maps within $I$ and zero maps otherwise. The index family permits repeated
intervals and is not required to be finite or countable.

Source: W. Crawley-Boevey, [*Decomposition of pointwise finite-dimensional persistence
modules*](https://arxiv.org/pdf/1210.0819v3#page=1), J. Algebra Appl. 14 (2015), Theorem 1.1,
p. 1, for totally ordered index sets with a countable dense subset in the order topology;
here the index set is $\mathbb R$. -/
theorem exists_iso_sigma_intervalModule (k : Type u) [Field k] (V : ℝ ⥤ ModuleCat.{u} k)
    (hV : ∀ t, FiniteDimensional k (V.obj t)) :
    ∃ (ι : Type u) (I : ι → Set ℝ) (hI : ∀ i, (I i).Nonempty ∧ (I i).OrdConnected),
      Nonempty (V ≅ ∐ fun i => intervalModule k (I i) (hI i).2) := by
  classical
  let bars := (OrdConnected.nonemptyEquivCutPair ℝ).symm
  let r (j : Cuts) : bar j := ⟨(bars j).2.1.choose, (bars j).2.1.choose_spec⟩
  let B (j : Cuts) := Module.Free.ChooseBasisIndex k ((pieceSystem V j).obj (r j).val)
  let F (j : Cuts) (_ : B j) := intervalModule k (bar j) (bars j).2.2
  have hi (j : Cuts) : Nonempty ((pieceSystem V j) ≅ ∐ F j) := by
    obtain ⟨e, _⟩ := IntervalCopies.exists_intervalCopiesIso (pieceSystem V j) (bars j).2.2
      (r j) (pieceSystem_iso_map V hV j) (Module.Free.chooseBasis k _) (fun t ht ↦
        Submodule.subsingleton_iff_eq_bot.mpr
          (piece_out V _ _ t (fun hin ↦ ht ((mem_bar j t).mpr hin))))
    exact ⟨e.symm⟩
  -- Flatten the interval index and the basis label into the required single small index type.
  exact ⟨Σ j, B j, fun z ↦ bar z.1, fun z ↦ (bars z.1).2,
    ⟨isoParts V hV ≪≫ Sigma.mapIso (fun j ↦ (hi j).some) ≪≫ sigmaSigmaIso B F⟩⟩

end MathlibExt.Topology.PersistenceModuleWanted
