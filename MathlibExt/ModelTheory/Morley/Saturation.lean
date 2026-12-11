/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ModelTheory.Morley.Basic
public import MathlibExt.ModelTheory.Morley.ElementaryChain
public import Mathlib.ModelTheory.Satisfiability

/-!
# Realizing types and $\aleph_1$-saturated models

This file builds, for a satisfiable theory `T` with only infinite models in a countable language
that is stable in every infinite cardinality, $\aleph_1$-saturated models of every cardinality
$\kappa \ge \aleph_1$, and shows that in such a model every infinite definable set is uncountable,
so has at least $\aleph_1$ elements. This is a weaker form of the model used in the proof that a
theory categorical in an uncountable cardinal has no Vaughtian pair (N. Ramsey, *Morley's
Categoricity Theorem*, UChicago VIGRE REU 2010, proof of Theorem 5.4), where every infinite
definable set has cardinality $\kappa$; the bound $\aleph_1$ suffices for that proof. See also
D. Marker, *Model Theory: An Introduction*, Springer GTM 217 (2002), §4.3 and §6.1.

## Main definitions

* `FirstOrder.Language.Theory.CompleteType.IsRealizedAlong`: a complete type over $A \subseteq M$
  is realized by a tuple of `N` along a map $A \to N$.

## Main results

* `FirstOrder.Language.Theory.CompleteType.exists_forall_paramSentence_mem`: compactness for
  types: a finitely satisfiable set of formulas with parameters from `A` extends to a complete
  type over `A`.
* `FirstOrder.Language.exists_elementaryEmbedding_forall_isRealizedAlong`: for infinite $\kappa$
  with `L.card ≤ κ`, a structure `M` with at most $\kappa$ elements and at most $\kappa$ complete
  $1$-types over itself has an elementary extension of size at most $\kappa$ realizing all these
  types.
* `FirstOrder.Language.ElementaryChain.IsUnion.isAleph1Saturated`: the union of a chain of
  uncountable cofinality in which every $1$-type over a stage is realized at a later stage is
  $\aleph_1$-saturated.
* `FirstOrder.Language.exists_isAleph1Saturated_of_stable`: a satisfiable theory with only
  infinite models in a countable language, stable in every infinite cardinality, has an
  $\aleph_1$-saturated model of every cardinality $\kappa \ge \aleph_1$.
* `FirstOrder.Language.IsAleph1Saturated.not_countable_defSet`: in an $\aleph_1$-saturated
  structure, every infinite definable set is uncountable.
* `FirstOrder.Language.exists_model_card_eq_forall_aleph_one_le_mk_defSet`: the consequence used
  in the proof of Morley's theorem: such a theory has, in every cardinality $\kappa \ge \aleph_1$,
  a model in which every infinite definable set has at least $\aleph_1$ elements.

## References

* N. Ramsey, *Morley's Categoricity Theorem*, UChicago VIGRE REU (2010), proof of Theorem 5.4.
* D. Marker, *Model Theory: An Introduction*, Springer GTM 217 (2002), §4.3 and §6.1.
-/

@[expose] public section

universe u₁ v₁ w₁ w₂

open Cardinal Set

namespace FirstOrder.Language

/-! ### Realizing complete types -/

namespace Theory.CompleteType

variable {L : Language.{u₁, v₁}} {M : Type w₁} [L.Structure M] {A : Set M} {α : Type w₂}

/-- The complete type `p` over `A` is realized by `v` in `N` along `f : A → N`: every formula
with parameters in `p` holds at `v` once its parameters are sent to `N` by `f`. -/
def IsRealizedAlong {N : Type*} [L.Structure N] (p : L.TypesOver A α) (f : A → N) (v : α → N) :
    Prop :=
  ∀ γ : L.ParamFormula A α, paramSentence γ.2.1 γ.2.2 ∈ p → γ.RealizeAlong f v

/-- Elementary embeddings preserve realizations of types. -/
theorem IsRealizedAlong.comp_elementaryEmbedding {N P : Type*} [L.Structure N] [L.Structure P]
    {p : L.TypesOver A α} {f : A → N} {v : α → N} (h : p.IsRealizedAlong f v)
    (e : N ↪ₑ[L] P) : p.IsRealizedAlong (e ∘ f) (e ∘ v) := fun γ hγ =>
  (γ.realizeAlong_comp_elementaryEmbedding e f v).2 (h γ hγ)

/-- Every complete type over `A` is realized in some structure, along some map of `A`, by a tuple
satisfying exactly the formulas with parameters in the type. -/
theorem exists_paramSentence_mem_iff_realizeAlong (p : L.TypesOver A α) :
    ∃ (N : Type (max u₁ v₁ w₁ w₂)) (_ : L.Structure N) (f : A → N) (v : α → N),
      ∀ γ : L.ParamFormula A α, paramSentence γ.2.1 γ.2.2 ∈ p ↔ γ.RealizeAlong f v := by
  obtain ⟨N, v, rfl⟩ := Theory.exists_modelType_is_realized_in _ p
  let _ : L.Structure N := (L.lhomWithConstants A).reduct N
  refine ⟨N, inferInstance, fun a => (L.con a : N), v, fun γ => ?_⟩
  rw [paramSentence, Theory.CompleteType.formula_mem_typeOf, realize_paramFormula']
  rfl

/-- A complete type contains a conjunction of any finitely many of its formulas with
parameters. -/
theorem paramSentence_finsetConj_mem (p : L.TypesOver A α)
    {s : Finset (L.ParamFormula A α)} (hs : ∀ γ ∈ s, paramSentence γ.2.1 γ.2.2 ∈ p) :
    paramSentence (ParamFormula.finsetConj s).2.1 (ParamFormula.finsetConj s).2.2 ∈ p := by
  obtain ⟨N, _, f, v, hv⟩ := p.exists_paramSentence_mem_iff_realizeAlong
  rw [hv, ParamFormula.realizeAlong_finsetConj]
  exact fun γ hγ => (hv γ).1 (hs γ hγ)

/-- A formula with parameters in a complete type over $A \subseteq M$, in finitely many variables,
is realized in `M`. -/
theorem exists_realizeAlong_of_mem [Finite α] (p : L.TypesOver A α)
    {γ : L.ParamFormula A α} (hγ : paramSentence γ.2.1 γ.2.2 ∈ p) :
    ∃ v : α → M, γ.RealizeAlong Subtype.val v := by
  by_contra h
  push Not at h
  have := paramSentence_mem_of_forall_imp γ.2.1 γ.2.2 γ.2.1.not γ.2.2 (fun v hv => (h v hv).elim)
    p hγ
  rw [paramSentence_not, Theory.CompleteType.not_mem_iff] at this
  exact this hγ

/-- Finitely many formulas with parameters in a complete type over $A \subseteq M$, in finitely
many variables, are realized simultaneously in `M`. -/
theorem exists_forall_realizeAlong_of_mem [Finite α] (p : L.TypesOver A α)
    {s : Finset (L.ParamFormula A α)} (hs : ∀ γ ∈ s, paramSentence γ.2.1 γ.2.2 ∈ p) :
    ∃ v : α → M, ∀ γ ∈ s, γ.RealizeAlong Subtype.val v := by
  obtain ⟨v, hv⟩ := p.exists_realizeAlong_of_mem (p.paramSentence_finsetConj_mem hs)
  exact ⟨v, (ParamFormula.realizeAlong_finsetConj s _ v).1 hv⟩

/-- A tuple of `M` realizes a complete type over $A \subseteq M$ (along the inclusion) iff it has
that type. -/
theorem isRealizedAlong_val_iff [Nonempty M] {p : L.TypesOver A α} {v : α → M} :
    p.IsRealizedAlong Subtype.val v ↔ L.tpOver A v = p := by
  refine ⟨fun h => Theory.CompleteType.ext_paramSentence fun n φ a => ?_, ?_⟩
  · rw [paramSentence_mem_tpOver]
    refine ⟨fun hv => by_contra fun hp => ?_, fun hp => h ⟨n, φ, a⟩ hp⟩
    rw [← Theory.CompleteType.not_mem_iff, ← paramSentence_not] at hp
    exact (h ⟨n, φ.not, a⟩ hp) hv
  · rintro rfl γ hγ
    rwa [paramSentence_mem_tpOver] at hγ

/-- **Compactness for types.** A set of formulas with parameters from $A \subseteq M$, every
finite subset of which is realized in `M`, is contained in a complete type over `A`. -/
theorem exists_forall_paramSentence_mem [Nonempty M] (Γ : Set (L.ParamFormula A α))
    (h : ∀ s : Finset (L.ParamFormula A α), ↑s ⊆ Γ →
      ∃ v : α → M, ∀ γ ∈ s, γ.RealizeAlong Subtype.val v) :
    ∃ p : L.TypesOver A α, ∀ γ ∈ Γ, paramSentence γ.2.1 γ.2.2 ∈ p := by
  classical
  let S : L[[A]][[α]].Theory := (fun γ : L.ParamFormula A α => paramSentence γ.2.1 γ.2.2) '' Γ
  have hsat :
      ((L[[A]].lhomWithConstants α).onTheory (L[[A]].completeTheory M) ∪ S).IsSatisfiable := by
    rw [isSatisfiable_iff_isFinitelySatisfiable]
    intro T0 hT0
    have hpre : ∀ ψ ∈ S, ∃ γ ∈ Γ, paramSentence γ.2.1 γ.2.2 = ψ := fun ψ h => h
    have : Nonempty (L.ParamFormula A α) := ⟨ParamFormula.verum⟩
    choose! g hgΓ hg using hpre
    obtain ⟨v, hv⟩ := h ((T0.filter (· ∈ S)).image g) (by
      intro γ hγ
      simp only [Finset.coe_image, Finset.coe_filter, Set.mem_image, Set.mem_ofPred_eq] at hγ
      obtain ⟨ψ, ⟨hψ, hS⟩, rfl⟩ := hγ
      exact hgΓ ψ hS)
    let _ := constantsOn.structure v
    have : M ⊨ (T0 : L[[A]][[α]].Theory) := by
      refine ⟨fun ψ hψ => ?_⟩
      rcases hT0 hψ with hT | hS
      · obtain ⟨σ, hσ, rfl⟩ := hT
        rw [LHom.realize_onSentence]
        exact hσ
      · rw [← hg ψ hS, ← Formula.realize_equivSentence_symm M _ v, paramSentence,
          _root_.Equiv.symm_apply_apply, realize_paramFormula]
        exact hv _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hψ, hS⟩))
    exact Model.isSatisfiable M
  by_contra hne
  push Not at hne
  refine (Theory.CompleteType.setOfPred_subset_eq_empty_iff S).1 ?_ hsat
  refine Set.eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨γ, hγ, hp'⟩ := hne p
  exact hp' (hp ⟨γ, hγ, rfl⟩)

end Theory.CompleteType

/-! ### Realizing all types over a model -/

section Realize

variable {L : Language.{0, 0}}

variable {M : Type} [L.Structure M]

/-- **Realizing all types over a model.** Let $\kappa$ be infinite with `L.card ≤ κ`. If `M` has
at most $\kappa$ elements and at most $\kappa$ complete $1$-types over itself, then `M` has an
elementary extension of size at most $\kappa$ in which every complete $1$-type over `M` is realized
(Marker, §4.3). The extension is obtained by compactness, realizing all the types simultaneously,
followed by the downward Löwenheim–Skolem theorem. -/
theorem exists_elementaryEmbedding_forall_isRealizedAlong [Nonempty M] {κ : Cardinal.{0}}
    (hκ : ℵ₀ ≤ κ) (hL : L.card ≤ κ) (hM : #M ≤ κ)
    (htypes : #(L.TypesOver (univ : Set M) Unit) ≤ κ) :
    ∃ (N : Type) (_ : L.Structure N) (e : M ↪ₑ[L] N), #N ≤ κ ∧
      ∀ p : L.TypesOver (univ : Set M) Unit, ∃ b : N,
        p.IsRealizedAlong (fun a => e a) (fun _ => b) := by
  classical
  -- one variable for each type, and the types realized simultaneously in a model of the
  -- elementary diagram
  let P := L.TypesOver (univ : Set M) Unit
  let Γ : Set (L.ParamFormula (univ : Set M) P) := {δ | ∃ (p : P) (γ : L.ParamFormula univ Unit),
    paramSentence γ.2.1 γ.2.2 ∈ p ∧ δ = γ.relabelVars (fun _ => p)}
  obtain ⟨r, hr⟩ := Theory.CompleteType.exists_forall_paramSentence_mem Γ (by
    intro s hs
    have hpre : ∀ δ ∈ Γ, ∃ (p : P) (γ : L.ParamFormula univ Unit),
        paramSentence γ.2.1 γ.2.2 ∈ p ∧ δ = γ.relabelVars (fun _ => p) := fun δ h => h
    have : Nonempty P := ⟨L.tpOver univ (fun _ => Classical.arbitrary M)⟩
    have : Nonempty (L.ParamFormula (univ : Set M) Unit) := ⟨ParamFormula.verum⟩
    choose! q g hg hδ using hpre
    have hF : ∀ p : P, ∃ m : Unit → M,
        ∀ γ ∈ (s.filter (q · = p)).image g, γ.RealizeAlong Subtype.val m := fun p =>
      p.exists_forall_realizeAlong_of_mem (by
        intro γ hγ
        simp only [Finset.mem_image, Finset.mem_filter] at hγ
        obtain ⟨δ, ⟨hδs, rfl⟩, rfl⟩ := hγ
        exact hg δ (hs hδs))
    choose m hm using hF
    refine ⟨fun p => m p (), fun δ hδs => ?_⟩
    rw [hδ δ (hs hδs), ParamFormula.realizeAlong_relabelVars]
    exact hm (q δ) (g δ) (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hδs, rfl⟩)))
  obtain ⟨N₀, w, rfl⟩ := Theory.exists_modelType_is_realized_in _ r
  let _ : L.Structure N₀ := (L.lhomWithConstants (univ : Set M)).reduct N₀
  have hpe : L.IsPartialElementary (univ : Set M) (fun a => (L.con a : N₀)) :=
    isPartialElementary_con_of_model
  -- cut down to size `κ`
  obtain ⟨S, hsS, hS⟩ := exists_elementarySubstructure_card_le_of_subset
    (range (fun a : (univ : Set M) => (L.con a : N₀)) ∪ range w) hκ
    ((Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hκ
      (Cardinal.mk_range_le.trans ((Cardinal.mk_univ).trans_le hM))
      (Cardinal.mk_range_le.trans htypes))) hL
  have hpe' : L.IsPartialElementary (univ : Set M)
      (fun a => (⟨L.con a, hsS (Or.inl ⟨a, rfl⟩)⟩ : S)) := fun n φ a => by
    rw [hpe n φ a, ← S.subtype.map_formula]
    rfl
  refine ⟨S, inferInstance, hpe'.toElementaryEmbedding, hS, fun p => ⟨⟨w p, hsS (Or.inr ⟨p, rfl⟩)⟩,
    fun γ hγ => ?_⟩⟩
  have h := hr _ ⟨p, γ, hγ, rfl⟩
  rw [paramSentence, Theory.CompleteType.formula_mem_typeOf, realize_paramFormula'] at h
  rw [ParamFormula.RealizeAlong, ← S.subtype.map_formula]
  simp only [ParamFormula.relabelVars, Formula.realize_relabel] at h
  convert h using 2
  ext (_ | _) <;> rfl

/-- Let $\kappa$ be infinite with `L.card ≤ κ`. If `M` has exactly $\kappa$ elements and at most
$\kappa$ complete $1$-types over itself, then `M` has an elementary extension of cardinality exactly
$\kappa$ in which every complete $1$-type over `M` is realized. -/
theorem exists_elementaryEmbedding_card_eq_forall_isRealizedAlong [Nonempty M]
    {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (hL : L.card ≤ κ) (hM : #M = κ)
    (htypes : #(L.TypesOver (univ : Set M) Unit) ≤ κ) :
    ∃ (N : Type) (_ : L.Structure N) (e : M ↪ₑ[L] N), #N = κ ∧
      ∀ p : L.TypesOver (univ : Set M) Unit, ∃ b : N,
        p.IsRealizedAlong (fun a => e a) (fun _ => b) := by
  obtain ⟨N, _, e, hN, h⟩ := exists_elementaryEmbedding_forall_isRealizedAlong hκ hL hM.le htypes
  exact ⟨N, inferInstance, e, hN.antisymm (hM ▸ Cardinal.mk_le_of_injective e.injective), h⟩

end Realize

/-! ### $\aleph_1$-saturated models -/

section Saturated

open ElementaryChain CategoryTheory

section Union

variable {L : Language.{u₁, v₁}}

/-- **Unions of type-realizing $\omega_1$-chains are $\aleph_1$-saturated.** Let `P` be the union
of an elementary chain indexed by a linear order of uncountable cofinality (such as $\omega_1$) in
which every complete $1$-type over a stage is realized at some later stage. Then `P` is
$\aleph_1$-saturated. -/
theorem ElementaryChain.IsUnion.isAleph1Saturated {ι : Type*} [LinearOrder ι]
    {C : ElementaryChain L ι} [∀ i, Nonempty (C.obj i)] {P : Type w₂} [L.Structure P] [Nonempty P]
    {g : ∀ i, C.obj i ↪[L] P} (hι : ℵ₀ < Order.cof ι) (hg : C.IsUnion g)
    (hreal : ∀ i, ∃ j, ∃ h : i ≤ j, ∀ q : L.TypesOver (univ : Set (C.obj i)) Unit,
      ∃ b : C.obj j, q.IsRealizedAlong (fun a => C.map i j h a) (fun _ => b)) :
    L.IsAleph1Saturated P := by
  classical
  intro A hA p
  -- `A` lies in the image of a stage `i`
  obtain ⟨i, hi⟩ := hg.exists_subset_range_of_countable hι hA
  choose g₀ hg₀ using fun a : A => hi a.2
  let e := hg.toElementaryEmbedding i
  let gA : A → (univ : Set (C.obj i)) := fun a => ⟨g₀ a, mem_univ _⟩
  have hgA : (e ∘ Subtype.val) ∘ gA = Subtype.val := funext fun a => hg₀ a
  -- the type `p`, pulled back to the stage `i`, extends to a complete type `q` over that stage
  obtain ⟨q, hq⟩ := Theory.CompleteType.exists_forall_paramSentence_mem
      ((fun γ : L.ParamFormula A Unit => γ.mapParams gA) ''
        {γ | paramSentence γ.2.1 γ.2.2 ∈ p}) (by
    intro s hs
    have hpre : ∀ δ ∈ (fun γ : L.ParamFormula A Unit => γ.mapParams gA) ''
        {γ | paramSentence γ.2.1 γ.2.2 ∈ p}, ∃ γ : L.ParamFormula A Unit,
          paramSentence γ.2.1 γ.2.2 ∈ p ∧ γ.mapParams gA = δ := fun δ h => h
    have : Nonempty (L.ParamFormula A Unit) := ⟨ParamFormula.verum⟩
    choose! pre hpre_mem hpre_eq using hpre
    obtain ⟨u, hu⟩ := p.exists_forall_realizeAlong_of_mem (s := s.image pre) (by
      simp only [Finset.mem_image]
      rintro _ ⟨δ, hδ, rfl⟩
      exact hpre_mem δ (hs hδ))
    have hχ : (ParamFormula.finsetConj s).RealizeAlong (e ∘ Subtype.val) u := by
      rw [ParamFormula.realizeAlong_finsetConj]
      intro δ hδ
      rw [← hpre_eq δ (hs hδ), ParamFormula.realizeAlong_mapParams, hgA]
      exact hu _ (Finset.mem_image_of_mem _ hδ)
    obtain ⟨v, hv⟩ :=
      (ParamFormula.exists_realizeAlong_comp_elementaryEmbedding_iff e _ _).1 ⟨u, hχ⟩
    exact ⟨v, (ParamFormula.realizeAlong_finsetConj s _ v).1 hv⟩)
  -- `q` is realized at a later stage `j`, hence `p` is realized in the union
  obtain ⟨j, hij, hj⟩ := hreal i
  obtain ⟨b, hb⟩ := hj q
  let E := hg.toElementaryEmbedding j
  refine ⟨E b, Theory.CompleteType.isRealizedAlong_val_iff.1 fun γ hγ => ?_⟩
  have h1 := hb.comp_elementaryEmbedding E _ (hq _ ⟨γ, hγ, rfl⟩)
  rw [ParamFormula.realizeAlong_mapParams] at h1
  have hf : (E ∘ fun a : (univ : Set (C.obj i)) => C.map i j hij a) ∘ gA = Subtype.val :=
    funext fun a => (hg.compat i j hij _).trans (hg₀ a)
  rwa [hf] at h1

end Union

variable {L : Language.{0, 0}}

/-- **One step of the construction of saturated models.** For a theory `T` stable in every infinite
cardinality, every model `M` of `T` of infinite cardinality $\kappa$ with `L.card ≤ κ` has an
elementary extension that is again a model of cardinality $\kappa$ and realizes every complete
$1$-type over `M`. -/
theorem Theory.exists_elementaryEmbedding_forall_isRealizedAlong_of_stable {T : L.Theory}
    (hstab : ∀ (M : Type) [L.Structure M] [M ⊨ T] (A : Set M), ℵ₀ ≤ #A →
      #(L.TypesOver A Unit) ≤ #A)
    {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (hL : L.card ≤ κ) (M : Type) [L.Structure M] [M ⊨ T]
    [Nonempty M] (hM : #M = κ) :
    ∃ (N : Type) (_ : L.Structure N) (e : M ↪ₑ[L] N), N ⊨ T ∧ #N = κ ∧
      ∀ p : L.TypesOver (univ : Set M) Unit, ∃ b : N,
        p.IsRealizedAlong (fun a => e a) (fun _ => b) := by
  have hu : #(univ : Set M) = κ := Cardinal.mk_univ.trans hM
  obtain ⟨N, _, e, hN, hreal⟩ := exists_elementaryEmbedding_card_eq_forall_isRealizedAlong hκ hL
    hM ((hstab M univ (hu ▸ hκ)).trans hu.le)
  exact ⟨N, inferInstance, e, e.elementarilyEquivalent.theory_model, hN, hreal⟩

/-- **Existence of $\aleph_1$-saturated models** of every cardinality $\kappa \ge \aleph_1$ for a
satisfiable theory with only infinite models in a countable language that is stable in every
infinite cardinality (Marker, §4.3 and §6.1): the union of an $\omega_1$-chain of models of size
$\kappa$, each realizing every $1$-type over the previous one. -/
theorem exists_isAleph1Saturated_of_stable (hL : L.card ≤ ℵ₀) {T : L.Theory}
    (hT : T.IsSatisfiable) (hInf : ∀ M : T.ModelType.{0, 0, 0}, Infinite M)
    (hstab : ∀ (M : Type) [L.Structure M] [M ⊨ T] (A : Set M), ℵ₀ ≤ #A →
      #(L.TypesOver A Unit) ≤ #A)
    {κ : Cardinal.{0}} (hκ : Cardinal.aleph 1 ≤ κ) :
    ∃ (N : Type) (_ : L.Structure N) (_ : N ⊨ T) (_ : Nonempty N), #N = κ ∧
      L.IsAleph1Saturated N := by
  classical
  have hκ₀ : ℵ₀ ≤ κ := aleph0_lt_aleph_one.le.trans hκ
  have hLκ : L.card ≤ κ := hL.trans hκ₀
  have hne : ∀ {N : Type}, #N = κ → Nonempty N := fun hN =>
    mk_ne_zero_iff.1 (hN ▸ (aleph0_pos.trans_le hκ₀).ne')
  obtain ⟨M₀, hM₀⟩ := Theory.exists_model_card_eq ⟨Classical.choice hT, hInf _⟩ κ hκ₀
    (by simpa using hLκ)
  let ι := (Ordinal.omega.{0} 1).ToType
  have : NoMaxOrder ι := Ordinal.noMaxOrder_omega_one_toType
  have : Nonempty ι := Ordinal.nonempty_toType_iff.2 (Ordinal.omega_pos 1).ne'
  -- the chain: models of `T` of cardinality `κ`, each step realizing all `1`-types
  have hstep : ∀ (N : Bundled.{0} L.Structure), N ⊨ T ∧ #N = κ →
      ∃ x : Σ N' : Bundled.{0} L.Structure, N ↪ₑ[L] N', (x.1 ⊨ T ∧ #x.1 = κ) ∧
        ∀ p : L.TypesOver (univ : Set N) Unit, ∃ b : x.1,
          p.IsRealizedAlong (fun a => x.2 a) (fun _ => b) := fun N h => by
    have : N ⊨ T := h.1
    have hN := h.2
    have := hne hN
    obtain ⟨N', _, e, hN', hcard, hreal⟩ :=
      Theory.exists_elementaryEmbedding_forall_isRealizedAlong_of_stable hstab hκ₀ hLκ N hN
    exact ⟨⟨⟨N', inferInstance⟩, e⟩, ⟨hN', hcard⟩, hreal⟩
  let I : InvariantSpec L ι :=
    { Inv := fun N => N ⊨ T ∧ #N = κ
      κ := κ
      start := ⟨M₀, inferInstance⟩
      start_inv := ⟨M₀.is_model, hM₀⟩
      step := fun _ N h => Classical.choose (hstep N h)
      step_inv := fun _ N h => (Classical.choose_spec (hstep N h)).1
      aleph0_le := hκ₀
      card_index_le := by rw [Cardinal.mk_toType, Ordinal.card_omega]; exact hκ
      card_start_le := hM₀.le
      card_step_le := fun _ N h _ => (Classical.choose_spec (hstep N h)).1.2.le }
  let S := I.toTransfiniteSpec
  have hinv : ∀ i, I.Inv (S.build.obj i) := I.build_inv
    (fun e h => by
      have := h.1
      exact ⟨e.toElementaryEmbedding.elementarilyEquivalent.theory_model,
        (Cardinal.mk_congr e.toEquiv).symm.trans h.2⟩)
    (fun i hi ih => by
      obtain ⟨j, hj⟩ := not_isMin_iff.1 hi.1
      have := (ih j hj).1
      refine ⟨(S.build.map j i hj.le).elementarilyEquivalent.theory_model,
        (S.card_build_obj_le i).antisymm ?_⟩
      exact (ih j hj).2.symm.le.trans
        (Cardinal.mk_le_of_injective (S.build.map j i hj.le).injective))
  have : ∀ i, Nonempty (S.build.obj i) := fun i => hne (hinv i).2
  let i₀ := Classical.arbitrary ι
  have : (S.build.obj i₀) ⊨ T := (hinv i₀).1
  have hU : Nonempty S.limit := ⟨S.toLimit i₀ (Classical.arbitrary _)⟩
  refine ⟨S.limit, inferInstance, (S.toLimit i₀).elementarilyEquivalent.theory_model, hU,
    S.card_limit_le.antisymm
      ((hinv i₀).2.symm.le.trans (Cardinal.mk_le_of_injective (S.toLimit i₀).injective)),
    S.isUnion_limit.isAleph1Saturated Ordinal.aleph0_lt_cof_omega_one_toType fun i => ?_⟩
  -- the step at `i` realizes all types over stage `i` at stage `i + 1`
  have hcov : i ⋖ Order.succ i := Order.covBy_succ i
  refine ⟨Order.succ i, hcov.le, fun q => ?_⟩
  obtain ⟨b, hb⟩ := (Classical.choose_spec (hstep _ (hinv i))).2 q
  let E := (I.buildSuccEquiv hcov (hinv i)).toElementaryEmbedding
  refine ⟨E b, fun γ hγ => ?_⟩
  have h1 := hb.comp_elementaryEmbedding E γ hγ
  have hf : (E ∘ fun a : (univ : Set (S.build.obj i)) => (I.step i _ (hinv i)).2 a) =
      fun a : (univ : Set (S.build.obj i)) => S.build.map i (Order.succ i) hcov.le a :=
    funext fun a => I.buildSuccEquiv_step hcov (hinv i) a
  rwa [hf] at h1

end Saturated

section DefSet

variable {L : Language.{u₁, v₁}}

/-- In an $\aleph_1$-saturated structure, every infinite definable set is uncountable. -/
theorem IsAleph1Saturated.not_countable_defSet {N : Type w₁} [L.Structure N] [Nonempty N]
    (hN : L.IsAleph1Saturated N) {n : ℕ} {φ : L.Formula (Unit ⊕ Fin n)} {a : Fin n → N}
    (hinf : (defSet φ a).Infinite) : ¬ (defSet φ a).Countable := by
  intro hc
  set D := defSet φ a
  let A : Set N := range a ∪ D
  let γφ : L.ParamFormula A Unit := ⟨n, φ, fun i => ⟨a i, Or.inl ⟨i, rfl⟩⟩⟩
  let neq : D → L.ParamFormula A Unit := fun d =>
    ⟨1, ∼((Term.var (Sum.inl ())).equal (Term.var (Sum.inr 0))), fun _ => ⟨d, Or.inr d.2⟩⟩
  have hneq : ∀ d (x : N), (neq d).RealizeAlong Subtype.val (fun _ => x) ↔ x ≠ d := fun d x => by
    simp [neq, ParamFormula.RealizeAlong]
  have hγφ : ∀ x : N, γφ.RealizeAlong Subtype.val (fun _ => x) ↔ x ∈ D := fun x => by
    simp only [ParamFormula.RealizeAlong, γφ, mem_defSet, D]
    rfl
  have hinj : Function.Injective neq := fun d d' h => by
    have := congrArg (fun γ : L.ParamFormula A Unit => Set.range γ.2.2) h
    simp only [neq, Set.range_const, Set.singleton_eq_singleton_iff] at this
    exact Subtype.ext (by simpa using congrArg Subtype.val this)
  obtain ⟨p, hp⟩ := Theory.CompleteType.exists_forall_paramSentence_mem (insert γφ (range neq)) (by
    intro s hs
    have hfin : (Subtype.val '' (neq ⁻¹' (s : Set (L.ParamFormula A Unit)))).Finite :=
      ((s.finite_toSet.preimage hinj.injOn).image _)
    obtain ⟨x, hxD, hxE⟩ := (hinf.sdiff hfin).nonempty
    refine ⟨fun _ => x, fun γ hγ => ?_⟩
    rcases hs hγ with rfl | ⟨d, rfl⟩
    · exact (hγφ x).2 hxD
    · exact (hneq d x).2 fun h => hxE ⟨d, hγ, h.symm⟩)
  obtain ⟨b, hb⟩ := hN A ((countable_range a).union hc) p
  have hb' := Theory.CompleteType.isRealizedAlong_val_iff.2 hb
  have hbD : b ∈ D := (hγφ b).1 (hb' γφ (hp _ (mem_insert _ _)))
  exact (hneq ⟨b, hbD⟩ b).1 (hb' _ (hp _ (mem_insert_of_mem _ ⟨_, rfl⟩))) rfl

end DefSet

section Packaged

variable {L : Language.{0, 0}}

/-- In an $\aleph_1$-saturated structure, every infinite definable set has at least $\aleph_1$
elements. -/
theorem IsAleph1Saturated.aleph_one_le_mk_defSet {N : Type} [L.Structure N] [Nonempty N]
    (hN : L.IsAleph1Saturated N) {n : ℕ} {φ : L.Formula (Unit ⊕ Fin n)} {a : Fin n → N}
    (hinf : (defSet φ a).Infinite) : Cardinal.aleph 1 ≤ #(defSet φ a) := by
  rw [← Cardinal.succ_aleph0]
  exact Order.succ_le_of_lt (not_le.1 fun h =>
    hN.not_countable_defSet hinf (Cardinal.le_aleph0_iff_set_countable.1 h))

/-- For a satisfiable theory with only infinite models in a countable language that is stable in
every infinite cardinality, and every $\kappa \ge \aleph_1$, there is a model of cardinality
$\kappa$ in which every infinite definable set has at least $\aleph_1$ elements. This is a weaker
form of the model used in the proof of Ramsey, Theorem 5.4, where every infinite definable set has
cardinality $\kappa$; the bound $\aleph_1$ suffices there. -/
theorem exists_model_card_eq_forall_aleph_one_le_mk_defSet (hL : L.card ≤ ℵ₀) {T : L.Theory}
    (hT : T.IsSatisfiable) (hInf : ∀ M : T.ModelType.{0, 0, 0}, Infinite M)
    (hstab : ∀ (M : Type) [L.Structure M] [M ⊨ T] (A : Set M), ℵ₀ ≤ #A →
      #(L.TypesOver A Unit) ≤ #A)
    {κ : Cardinal.{0}} (hκ : Cardinal.aleph 1 ≤ κ) :
    ∃ (N : Type) (_ : L.Structure N) (_ : N ⊨ T) (_ : Nonempty N), #N = κ ∧
      ∀ (n : ℕ) (φ : L.Formula (Unit ⊕ Fin n)) (a : Fin n → N), (defSet φ a).Infinite →
        Cardinal.aleph 1 ≤ #(defSet φ a) := by
  obtain ⟨N, _, _, _, hN, hsat⟩ := exists_isAleph1Saturated_of_stable hL hT hInf hstab hκ
  exact ⟨N, _, inferInstance, inferInstance, hN, fun n φ a hinf => hsat.aleph_one_le_mk_defSet hinf⟩

end Packaged

end FirstOrder.Language
