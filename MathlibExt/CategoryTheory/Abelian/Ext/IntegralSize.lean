/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.GroupTheory.Torsion
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Tactic

/-!
# The integral dual and first Ext of an abelian group

Countability of both groups forces finite generation. The key size checks use the rational
coefficient sequence and reduction modulo two. No classification of countably generated groups
or choice of topology on the character group is involved.

Reference: A. Hatcher, *Algebraic Topology*, author's online edition
(https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §3.F, Proposition 3F.12, pp. 318–320.
-/

noncomputable section
open Submodule
namespace AddCommGrpCat.IntegralSize
variable {A : Type*} [AddCommGroup A]

private abbrev D := AddCircle (1 : ℚ)

private abbrev Ch (M : Type*) [AddCommGroup M] := M →+ D

private lemma separate (P : Submodule ℤ A) {a : A} (ha : a ∉ P) :
    ∃ c : Ch A, (∀ b ∈ P, c b = 0) ∧ c a ≠ 0 := by
  have hz : P.mkQ a ≠ 0 := by simpa using ha
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hz
  refine ⟨c.comp P.mkQ.toAddMonoidHom, ?_, hc⟩
  intro b hb
  exact (congrArg c ((Submodule.Quotient.mk_eq_zero P).mpr hb)).trans (map_zero _)

private structure Step (A : Type*) [AddCommGroup A] where
  span : Submodule ℤ A
  fg : span.FG
  χ : Ch A
-- Preserve a character on the current finite span while disagreeing with the next
-- listed character on a larger one.

private lemma nextStep (h : ¬ Module.Finite ℤ A) (s : Step A) (g : Ch A) :
    ∃ t : Step A, s.span ≤ t.span ∧ (∀ b ∈ s.span, t.χ b = s.χ b) ∧ ∃ b ∈ t.span, t.χ b ≠ g b := by
  classical
  have ne : s.span ≠ ⊤ := fun he ↦ h ⟨he ▸ s.fg⟩
  obtain ⟨a, ha⟩ : ∃ a : A, a ∉ s.span := by simpa [Submodule.eq_top_iff'] using ne
  obtain ⟨u, hu, hu'⟩ := separate s.span ha
  let χ := if s.χ a = g a then s.χ + u else s.χ
  have ha' : a ∈ s.span ⊔ ℤ ∙ a :=
    (show ℤ ∙ a ≤ s.span ⊔ ℤ ∙ a from le_sup_right) (Submodule.mem_span_singleton_self a)
  refine ⟨⟨_, s.fg.sup (Submodule.fg_span_singleton a), χ⟩, le_sup_left, ?_, a, ha', ?_⟩
  · intro b hb; by_cases he : s.χ a = g a <;> simp [χ, he, hu b hb]
  · by_cases he : s.χ a = g a <;> simp [χ, he, hu']

private lemma not_countable_char (h : ¬ Module.Finite ℤ A) : ¬ Countable (Ch A) := by
  classical
  intro hc
  obtain ⟨g, hg⟩ := exists_surjective_nat (Ch A)
  let seq : ℕ → Step A := Nat.rec (⟨⊥, Submodule.fg_bot, 0⟩ : Step A)
    (fun n s ↦ (nextStep h s (g n)).choose)
  have hp (n : ℕ) := (nextStep h (seq n) (g n)).choose_spec
  have hm : Monotone fun n ↦ (seq n).span := monotone_nat_of_le_succ fun i ↦ (hp i).1
  have compat {i j : ℕ} (hij : i ≤ j) {a : A} (ha : a ∈ (seq i).span) :
      (seq j).χ a = (seq i).χ a := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hj ih => exact ((hp j).2.1 a (hm hj ha)).trans ih
  let P := ⨆ i, (seq i).span
  have someStage (x : P) : ∃ i, x.val ∈ (seq i).span :=
    (Submodule.mem_iSup_of_directed _ hm.directed_le).mp x.property
  let v (x : P) := (seq (someStage x).choose).χ x.val
  have hv (x : P) (i : ℕ) (hi : x.val ∈ (seq i).span) : v x = (seq i).χ x.val :=
    (compat (Nat.le_max_left _ i) (someStage x).choose_spec).symm.trans
      (compat (Nat.le_max_right _ i) hi)
  let χ : Ch P := {
    toFun := v
    map_zero' := (hv 0 0 (Submodule.zero_mem _)).trans (map_zero _)
    map_add' x y := by
      let i := max (someStage x).choose (someStage y).choose
      have hx : x.val ∈ (seq i).span := hm (Nat.le_max_left ..) (someStage x).choose_spec
      have hy : y.val ∈ (seq i).span := hm (Nat.le_max_right ..) (someStage y).choose_spec
      rw [hv x i hx, hv y i hy, hv (x + y) i ((seq i).span.add_mem hx hy)]; exact map_add _ _ _ }
  obtain ⟨c, he⟩ := CharacterModule.dual_surjective_of_injective P.subtype P.injective_subtype χ
  obtain ⟨n, hn⟩ := hg c
  obtain ⟨a, ha, hne⟩ := (hp n).2.2
  let x : P := ⟨a, le_iSup (fun k ↦ (seq k).span) (n + 1) ha⟩
  have hv' : c a = χ x := congrArg (fun d : CharacterModule P ↦ d x) he
  exact hne ((hv x (n + 1) ha).symm.trans (hv'.symm.trans (congrArg (fun d : Ch A ↦ d a) hn).symm))

open CategoryTheory Abelian AddCommGrpCat
universe w

private lemma count_middle {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (f : U →+ V) (g : V →+ W) (h : g.ker ≤ f.range) [Countable U] [Countable W] : Countable V := by
  let _ : Countable f.range := f.rangeRestrict_surjective.countable
  let _ : Countable g.ker := (Set.inclusion_injective h).countable
  let _ : Countable (V ⧸ g.ker) := (QuotientAddGroup.quotientKerEquivRange g).injective.countable
  exact Countable.of_equiv _ (AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := g.ker)).symm

private lemma count_hom_fg {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Countable N]
    [Module.Finite ℤ M] : Countable (M →+ N) := by
  obtain ⟨n, v, hv⟩ :=
    Submodule.fg_iff_exists_fin_generating_family.mp (Module.Finite.fg_top (R := ℤ) (M := M))
  apply Function.Injective.countable (f := fun f : M →+ N ↦ fun i ↦ f (v i))
  intro f g h; ext x
  apply LinearMap.eqOn_span (s := Set.range v) (f := f.toIntLinearMap) (g := g.toIntLinearMap)
  · rintro y ⟨i, rfl⟩; exact congrFun h i
  · rw [hv]; exact Submodule.mem_top
/-- **Countability of rational-circle characters detects finite generation.**
For an abelian group $A$, the group of all additive homomorphisms from $A$ to
$\mathbb Q/\mathbb Z$ is countable precisely when $A$ is finitely generated. The characters
are algebraic, not continuous characters of a given topological group.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=327),
author's online edition, §3.F, Proposition 3F.12, pp. 318–320, for the related integral
Hom–Ext cardinality obstruction. This rational-circle criterion is derived here, not stated
in that proposition. -/
public theorem countable_characters_iff (M : Type*) [AddCommGroup M] :
    Countable (M →+ AddCircle (1 : ℚ)) ↔ Module.Finite ℤ M :=
  ⟨fun hc ↦ by_contra fun h ↦ not_countable_char h hc, fun _ ↦ count_hom_fg⟩

private abbrev Z := of ℤ

private abbrev F₂ := of (ZMod 2)

private abbrev modSeq : ShortComplex AddCommGrpCat.{0} := ShortComplex.mk
  (ofHom (nsmulAddMonoidHom (α := ℤ) 2)) (ofHom (Int.castAddHom (ZMod 2))) (by
    apply int_hom_ext; change ((2 • (1 : ℤ) : ℤ) : ZMod 2) = 0; decide)

private lemma modSES : modSeq.ShortExact where
  exact := ShortComplex.ab_exact_iff_range_eq_ker.mpr
    ((Int.range_nsmulAddMonoidHom 2).trans (ZMod.ker_intCastAddHom 2).symm)
  mono_f := (mono_iff_injective _).mpr (fun x y h ↦ by
    change (2 : ℕ) • (x : ℤ) = 2 • (y : ℤ) at h
    simpa only [nsmul_eq_mul, Nat.cast_ofNat, mul_right_inj' (by decide : (2 : ℤ) ≠ 0)] using h)
  epi_g := (AddCommGrpCat.epi_iff_surjective _).mpr (ZMod.intCast_surjective (n := 2))

private abbrev ratSeq : ShortComplex AddCommGrpCat.{0} := ShortComplex.mk
  (ofHom (Int.castAddHom ℚ)) (ofHom (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ)))) (by
    apply ConcreteCategory.hom_ext; intro z
    change (↑((z : ℤ) : ℚ) : D) = 0
    exact (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr ⟨z, by simp⟩)

private lemma ratSES : ratSeq.ShortExact where
  exact := ShortComplex.ab_exact_iff_range_eq_ker.mpr (by
    change (Int.castAddHom ℚ).range = (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).ker
    rw [Int.range_castAddHom, QuotientAddGroup.ker_mk'])
  mono_f := (AddCommGrpCat.mono_iff_injective _).mpr (Int.cast_injective (α := ℚ))
  epi_g := (AddCommGrpCat.epi_iff_surjective _).mpr
    (QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)))
variable [HasExt.{w} AddCommGrpCat.{0}]

private abbrev E (A : Type) [AddCommGroup A] := Ext.{w} (of A) Z 1

private def δ {S : ShortComplex AddCommGrpCat.{0}} (hs : S.ShortExact) (A : AddCommGrpCat.{0}) :
    (A ⟶ S.X₃) →+ Ext.{w} A S.X₁ 1 :=
  (hs.extClass.postcomp A rfl).comp Ext.addEquiv₀.symm.toAddMonoidHom

private lemma lift_of_δ {S : ShortComplex AddCommGrpCat.{0}} (hs : S.ShortExact)
    {A : AddCommGrpCat.{0}} {f : A ⟶ S.X₃} (h : δ hs A f = 0) : ∃ g : A ⟶ S.X₂, g ≫ S.g = f := by
  obtain ⟨v, hv⟩ := Ext.covariant_sequence_exact₃ A hs (Ext.mk₀ f) rfl h
  obtain ⟨g, rfl⟩ := Ext.addEquiv₀.symm.surjective v
  exact ⟨g, (Ext.mk₀_bijective.{w} _ _).injective ((Ext.mk₀_comp_mk₀ g S.g).symm.trans hv)⟩

private lemma count_modHom (M : Type) [AddCommGroup M] [Countable (M →+ ℤ)]
    [Countable (E.{w} M)] : Countable (M →+ ZMod 2) := by
  let U := of M
  have : Countable (U ⟶ Z) := (homAddEquiv (M := U) (N := Z)).injective.countable
  let f : (U ⟶ Z) →+ (U ⟶ F₂) := {
    toFun g := g ≫ modSeq.g
    map_zero' := Limits.zero_comp
    map_add' := fun _ _ ↦ Preadditive.add_comp .. }
  have : Countable (U ⟶ F₂) := count_middle f (δ modSES U) (fun x hx ↦ lift_of_δ modSES hx)
  exact (homAddEquiv (M := U) (N := F₂)).symm.injective.countable

private abbrev subSeq {M : Type} [AddCommGroup M] (B : Submodule ℤ M) :
    ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk (ofHom B.subtype.toAddMonoidHom) (ofHom B.mkQ.toAddMonoidHom) (by
    ext x; exact (Submodule.Quotient.mk_eq_zero _).mpr x.property)
omit [HasExt.{w} AddCommGrpCat.{0}] in
private lemma subSES {M : Type} [AddCommGroup M] (B : Submodule ℤ M) : (subSeq B).ShortExact where
  exact := (subSeq B).ab_exact_iff.mpr (by
    intro x hx; exact ⟨⟨x, (Submodule.Quotient.mk_eq_zero B).mp hx⟩, rfl⟩)
  mono_f := (AddCommGrpCat.mono_iff_injective _).mpr B.injective_subtype
  epi_g := (AddCommGrpCat.epi_iff_surjective _).mpr B.mkQ_surjective

private lemma count_ext_quot {M : Type} [AddCommGroup M] (B : Submodule ℤ M) (hB : B.FG)
    [Countable (E.{w} M)] : Countable (E.{w} (M ⧸ B)) := by
  let _ : Module.Finite ℤ B := Module.Finite.iff_fg.mpr hB
  have : Countable (B →+ ℤ) := count_hom_fg
  have : Countable (of B ⟶ Z) := (homAddEquiv (M := of B) (N := Z)).injective.countable
  have : Countable (Ext.{w} (of B) Z 0) := Ext.addEquiv₀.injective.countable
  exact count_middle ((subSES B).extClass.precomp Z (by decide : 1 + 0 = 1))
    ((Ext.mk₀ (subSeq B).g).precomp Z rfl)
    (fun x hx ↦ Ext.contravariant_sequence_exact₃ (subSES B) Z x hx (by decide : 1 + 0 = 1))
/-- **Countable integral Ext forces finite torsion.**
If $\mathrm{Ext}^1(A, \mathbb Z)$ is countable, the torsion subgroup of $A$ is finite, even if
the integral dual is uncountable or the whole group is not finitely generated.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=327),
author's online edition, §3.F, Proposition 3F.12, pp. 318–320, for the obstruction from
torsion subgroups in the proof. The separate implication from countability of Ext alone is
derived here. -/
public theorem finite_torsion {M : Type} [AddCommGroup M]
    [Countable (Ext.{w} (of M) (of ℤ) 1)] : Finite (AddCommGroup.torsion M) := by
  let T := AddCommGroup.torsion M
  let i := T.subtype.toIntLinearMap
  have extn (c : Ch T) := CharacterModule.dual_surjective_of_injective i Subtype.val_injective c
  let ext (c : Ch T) := (extn c).choose
  let v (c : Ch T) : E.{w} M := δ ratSES (of M) (ofHom (ext c))
  have hi : Function.Injective v := by
    intro c d eq
    have hz : δ ratSES (of M) (ofHom (ext c) - ofHom (ext d)) = 0 :=
      (map_sub ..).trans (sub_eq_zero.mpr eq)
    obtain ⟨q, hq⟩ := lift_of_δ ratSES hz
    ext x
    have qx : q.hom x.val = 0 := (isOfFinAddOrder_iff_eq_zero (q.hom x.val)).mp
      (AddCommGroup.le_comap_torsion q.hom x.property)
    have e := ConcreteCategory.congr_hom hq x.val
    change (ratSeq.g.hom (q.hom x.val)) = (ext c x.val) - (ext d x.val) at e
    rw [qx, map_zero] at e
    have hc : ext c x.val = c x := congrArg (fun f : Ch T ↦ f x) (extn c).choose_spec
    have hd : ext d x.val = d x := congrArg (fun f : Ch T ↦ f x) (extn d).choose_spec
    exact hc.symm.trans ((sub_eq_zero.mp e.symm).trans hd)
  have hc := hi.countable
  have fg := (countable_characters_iff T).mp hc
  have : AddGroup.FG T := Module.Finite.iff_addGroup_fg.mp fg
  exact AddCommGroup.finite_of_fg_isAddTorsion T (fun x ↦ by
    obtain ⟨k, hk, he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp x.property
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk, Subtype.ext he⟩)

section Elementary
omit [HasExt.{w} AddCommGrpCat.{0}]

private abbrev dbl (M : Type*) [AddCommGroup M] := (2 • (LinearMap.id : M →ₗ[ℤ] M)).range

private lemma finiteMod {M : Type} [AddCommGroup M] [Countable (M →+ ZMod 2)] :
    Finite (M ⧸ dbl M) := by
  classical
  let V := M ⧸ dbl M
  let q := (dbl M).mkQ
  have hk (x : V) : 2 • x = 0 := by
    obtain ⟨a, rfl⟩ := (dbl M).mkQ_surjective x
    rw [← map_nsmul]; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨a, rfl⟩
  let _ : Module (ZMod 2) V := AddCommGroup.zmodModule hk
  have cnt : Countable (V →ₗ[ZMod 2] ZMod 2) := by
    apply Function.Injective.countable
      (f := fun f : V →ₗ[ZMod 2] ZMod 2 ↦ f.toAddMonoidHom.comp q.toAddMonoidHom)
    intro f g h; ext x; obtain ⟨a, rfl⟩ := (dbl M).mkQ_surjective x; exact DFunLike.congr_fun h a
  let b := Module.Free.chooseBasis (ZMod 2) V
  let I := Module.Free.ChooseBasisIndex (ZMod 2) V
  have cb : Countable (I → ZMod 2) := (b.constr (M':=ZMod 2) (ZMod 2)).injective.countable
  have : Finite I := by_contra fun hi ↦ by
    let _ : Infinite I := not_finite_iff_infinite.mp hi
    have : Countable (ℕ → ZMod 2) :=
      (Infinite.natEmbedding I).injective.surjective_comp_right.countable
    obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → ZMod 2)
    obtain ⟨n, hn⟩ := hg fun i ↦ g i i + 1
    exact (show (1:ZMod 2) ≠ 0 by decide) (by simpa using (congrFun hn n).symm)
  have : Finite (I →₀ ZMod 2) := Finite.of_injective _ Finsupp.equivFunOnFinite.injective
  exact Finite.of_injective b.repr b.repr.injective

private lemma fg_of_quot_finite {M : Type} [AddCommGroup M] (B : Submodule ℤ M) (hB : B.FG)
    [Finite (M ⧸ B)] : Module.Finite ℤ M := by
  apply Module.Finite.of_fg_top; apply Submodule.fg_of_fg_map_of_fg_inf_ker B.mkQ
  · rw [Submodule.map_top, B.range_mkQ]; exact Module.Finite.fg_top
  · simpa using hB

private lemma fg_lifts {M : Type} [AddCommGroup M] (B : Submodule ℤ M) [Finite (M ⧸ B)] :
    ∃ S : Submodule ℤ M, S.FG ∧ S ⊔ B = ⊤ := by
  classical
  choose rep hr using B.mkQ_surjective
  let S := Submodule.span ℤ (Set.range rep)
  refine ⟨S, Submodule.fg_span (Set.finite_range _), Submodule.eq_top_iff'.mpr fun x ↦ ?_⟩
  have hx : x - rep (B.mkQ x) ∈ B := (Submodule.Quotient.mk_eq_zero B).mp (by
    change B.mkQ (x - _) = 0; rw [map_sub, hr, sub_self])
  exact Submodule.mem_sup.mpr ⟨_, Submodule.subset_span (Set.mem_range_self _), _, hx, by abel⟩

private lemma half_surj {M : Type} [AddCommGroup M] (S : Submodule ℤ M) (hS : S ⊔ dbl M = ⊤) :
    Function.Surjective fun x : M ⧸ S ↦ 2 • x := by
  intro y; obtain ⟨a, rfl⟩ := S.mkQ_surjective y
  have hmem : a ∈ S ⊔ dbl M := hS ▸ (Submodule.mem_top : a ∈ (⊤ : Submodule ℤ M))
  obtain ⟨b, hb, _, ⟨d, rfl⟩, he⟩ := Submodule.mem_sup.mp hmem
  refine ⟨S.mkQ d, ?_⟩
  rw [← he, map_add, show S.mkQ b = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hb, zero_add]
  exact (map_nsmul S.mkQ 2 d).symm

private lemma roots {M : Type} [AddCommGroup M] (h : Function.Surjective fun a : M ↦ 2 • a)
    (x : M) (n : ℕ) : ∃ y : M, (2 ^ n : ℕ) • y = x := by
  induction n with
  | zero => exact ⟨x, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih; obtain ⟨y, hy⟩ := h z
    change (2 : ℕ) • y = z at hy
    exact ⟨y, by rw [pow_succ, mul_smul, hy, hz]⟩

private lemma structure_fg {M : Type} [AddCommGroup M] [Finite (M ⧸ dbl M)]
    (h : ∀ B : Submodule ℤ M, B.FG → Finite (AddCommGroup.torsion (M ⧸ B))) :
    Module.Finite ℤ M := by
  classical
  obtain ⟨S, hS, hs⟩ := fg_lifts (dbl M)
  let V := M ⧸ S
  have : Finite (AddCommGroup.torsion V) := h S hS
  by_cases ht : ∀ x : V, IsOfFinAddOrder x
  · have : Finite V := Finite.of_injective (fun x : V ↦ (⟨x, ht x⟩ : AddCommGroup.torsion V))
      (fun _ _ he ↦ congrArg Subtype.val he)
    exact fg_of_quot_finite S hS
  push Not at ht; obtain ⟨x, hx⟩ := ht
  obtain ⟨a, ha⟩ := S.mkQ_surjective x
-- A large iterated half of x gives torsion after quotienting by the extra generator.
  -- The order of the entire torsion subgroup would have to be divisible by this power of two.
  let B := S ⊔ ℤ ∙ a
  have hB : B.FG := hS.sup (Submodule.fg_span_singleton _)
  let T := AddCommGroup.torsion (M ⧸ B)
  have : Finite T := h B hB
  let L := Nat.card T
  have hL : 0 < L := Nat.card_pos
  let N := 2 ^ L
  have hN : L < N := Nat.lt_two_pow_self
  obtain ⟨y, hy⟩ := roots (half_surj S hs) x L
  obtain ⟨u, hu⟩ := S.mkQ_surjective y
  have hSu : (N : ℕ) • u - a ∈ S := (Submodule.Quotient.mk_eq_zero _).mp (by
    change S.mkQ (_ - _) = 0; rw [map_sub, map_nsmul, hu, ha, hy, sub_self])
  have hBu : N • u ∈ B :=
    Submodule.mem_sup.mpr ⟨_, hSu, a, Submodule.mem_span_singleton_self _, by abel⟩
  have hTu : IsOfFinAddOrder (B.mkQ u) := isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨N, by positivity, by rw [← map_nsmul]; exact (Submodule.Quotient.mk_eq_zero _).mpr hBu⟩
  let t : T := ⟨B.mkQ u, hTu⟩
  have hk : L • u ∈ B := (Submodule.Quotient.mk_eq_zero _).mp (by
    change B.mkQ (L • u) = 0; rw [map_nsmul]
    exact congrArg Subtype.val (card_nsmul_eq_zero' (x := t)))
  obtain ⟨s, hs', z, hz, hez⟩ := Submodule.mem_sup.mp hk
  obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hz
  have hyL : L • y = k • x := by
    have he := congrArg S.mkQ hez
    rw [map_add, map_zsmul, map_nsmul, hu, ha,
      show S.mkQ s = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hs', zero_add] at he
    exact he.symm
  have hmul : (L : ℤ) • x = ((N : ℤ) * k) • x := by
    rw [mul_smul, ← hyL, natCast_zsmul, natCast_zsmul, ← hy, smul_comm]
  have hzero : ((L : ℤ) - (N : ℤ) * k) • x = 0 := by rw [sub_smul, hmul, sub_self]
  have hEq : (L : ℤ) = (N : ℤ) * k := sub_eq_zero.mp (by_contra fun hne ↦
    hx (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨_, hne, hzero⟩))
  have hd : N ∣ L := by exact_mod_cast (show (N : ℤ) ∣ (L : ℤ) from ⟨k, hEq⟩)
  exact False.elim (hN.not_ge (Nat.le_of_dvd hL hd))
end Elementary

private lemma fg_of_both (M : Type) [AddCommGroup M] [Countable (M →+ ℤ)]
    [Countable (E.{w} M)] : Module.Finite ℤ M := by
  have := count_modHom.{w} M
  have := finiteMod (M := M)
  apply structure_fg
  intro B hB; have := count_ext_quot.{w} B hB; exact finite_torsion.{w}

/-- **Finite generation detected by integral Hom and Ext.**
An abelian group $A$ is finitely generated if and only if both $\mathrm{Hom}(A, \mathbb Z)$ and
$\mathrm{Ext}^1(A, \mathbb Z)$ are countable. No cardinality hypothesis on $A$ is needed.
The extension group is Yoneda Ext in the category of abelian groups.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=327),
author's online edition, §3.F, Proposition 3F.12, pp. 318–320, for the implication from a
non-finitely generated group to uncountability of at least one of the two groups. The converse
countability assertion for finitely generated groups is derived here. -/
public theorem finite_iff_countable (M : Type) [AddCommGroup M] : Module.Finite ℤ M ↔
    Countable (M →+ ℤ) ∧ Countable (Ext.{w} (of M) (of ℤ) 1) := by
  constructor
  · intro hM; refine ⟨count_hom_fg, ?_⟩
    let _ : Countable (Ch M) := count_hom_fg
    have : Countable (of M ⟶ of D) := (homAddEquiv (M := of M) (N := of D)).injective.countable
    have hs : Function.Surjective (δ.{w} ratSES (of M)) := by
      intro e
      have hz : e.comp (Ext.mk₀ ratSeq.f) (add_zero 1) = 0 := Ext.eq_zero_of_injective (I := of ℚ) _
      obtain ⟨v, hv⟩ := Ext.covariant_sequence_exact₁ (of M) ratSES e hz rfl
      obtain ⟨f, rfl⟩ := Ext.addEquiv₀.symm.surjective v; exact ⟨f, hv⟩
    exact hs.countable
  · rintro ⟨_, _⟩; exact fg_of_both M

end AddCommGrpCat.IntegralSize

end
