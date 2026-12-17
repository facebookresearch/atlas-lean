/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ModelTheory.Morley.Basic
public import Mathlib.ModelTheory.Skolem
public import Mathlib.ModelTheory.Satisfiability
import MathlibExt.Combinatorics.InfiniteRamsey
import Mathlib.Data.Finset.Sort
import Mathlib.ModelTheory.Encoding

/-!
# Order indiscernibles and Ehrenfeucht–Mostowski models

This file constructs, for a theory `T` with infinite models in a countable language, models of
every infinite cardinality $\kappa$ that realize few types: at most $|A| + \aleph_0$ types over
every set of parameters `A`. These are the Ehrenfeucht–Mostowski models used to show that a theory
categorical in an uncountable cardinal is $\omega$-stable.

We follow N. Ramsey, *Morley's Categoricity Theorem* (UChicago VIGRE REU 2010), §5 (Def. 5.1,
Def. 5.2, Thm. 5.3), and D. Marker, *Model Theory: An Introduction* (2002), §5.2.

## Main definitions

* `FirstOrder.Language.IsOrderIndiscernible L x`: `x : I → M` is a sequence of order
  indiscernibles indexed by the linear order `I` (Ramsey, Def. 5.1).
* `FirstOrder.Language.skolem₁Axioms L`, `FirstOrder.Language.Theory.withSkolem₁`: the Skolem
  axioms for the Skolem functions of `L.skolem₁`, and the one-step Skolemization of a theory.
* `FirstOrder.Language.skolem₁Hull L x`: the Skolem hull of the range of `x`, as an elementary
  `L`-substructure (after Ramsey, Def. 5.2, which takes the hull in a full Skolem expansion).

## Main results

* `FirstOrder.Language.IsOrderIndiscernible.realize_comp_iff`: order indiscernibles satisfy the
  same formulas at any two tuples ordered in the same way.
* `FirstOrder.Language.Substructure.skolem₁Axioms_reduct_isElementary`: Skolem hulls are
  elementary (for any interpretation of the Skolem functions satisfying the Skolem axioms).
* `FirstOrder.Language.Theory.exists_isOrderIndiscernible`: existence of order indiscernibles of
  any order type, by compactness and the infinite Ramsey theorem.
* `FirstOrder.Language.IsOrderIndiscernible.mk_range_tpOver_skolem₁Hull_le`: the Skolem hull of
  well-ordered indiscernibles realizes at most $|A| + \aleph_0$ types over every `A` (Ramsey, proof
  of Thm. 5.3).
* `FirstOrder.Language.Theory.exists_model_mk_range_tpOver_le`: Ehrenfeucht–Mostowski models of
  every infinite cardinality with few types (Ramsey, Thm. 5.3; Marker, §5.2).
-/

@[expose] public section

universe u v w w'

open Cardinal Set

namespace FirstOrder

namespace Language

open Structure

section OrderIndiscernibles

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {I : Type*} [LinearOrder I]

variable (L) in
/-- A sequence `x : I → M` indexed by a linear order is a sequence of *order indiscernibles* if it
is injective and any two strictly increasing tuples from `I` of the same length satisfy the same
formulas (Ramsey, Def. 5.1; Marker, §5.2). -/
structure IsOrderIndiscernible (x : I → M) : Prop where
  injective : Function.Injective x
  realize_iff : ∀ {n : ℕ} (φ : L.Formula (Fin n)) {s t : Fin n → I}, StrictMono s → StrictMono t →
    (φ.Realize (x ∘ s) ↔ φ.Realize (x ∘ t))

namespace IsOrderIndiscernible

variable {x : I → M}

/-- Order indiscernibles satisfy the same formulas at any two tuples, indexed by a finite type,
which are ordered in the same way. -/
theorem realize_comp_iff (hx : L.IsOrderIndiscernible x) {J : Type*} [Finite J]
    (φ : L.Formula J) {σ τ : J → I} (h : ∀ a b, σ a < σ b ↔ τ a < τ b) :
    φ.Realize (x ∘ σ) ↔ φ.Realize (x ∘ τ) := by
  classical
  have := Fintype.ofFinite J
  set F := Finset.univ.image σ
  let e := F.orderEmbOfFin rfl
  have hk : ∀ j, ∃ i, e i = σ j := fun j => by
    have : σ j ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]; simp [F]
    exact this
  choose k hk using hk
  have hb : ∀ i, ∃ b, σ b = e i := fun i => by
    have : e i ∈ F := F.orderEmbOfFin_mem rfl i
    simp only [F, Finset.mem_image, Finset.mem_univ, true_and] at this
    exact this
  choose b hb using hb
  have hτ : ∀ a c, σ a = σ c → τ a = τ c := fun a c hac =>
    le_antisymm (not_lt.1 fun h' => ((h c a).2 h').ne hac.symm)
      (not_lt.1 fun h' => ((h a c).2 h').ne hac)
  let g : Fin F.card → I := fun i => τ (b i)
  have hg : StrictMono g := fun i i' hii' => by
    refine (h _ _).1 ?_
    rw [hb, hb]
    exact e.strictMono hii'
  have hgk : ∀ j, g (k j) = τ j := fun j => hτ _ _ ((hb _).trans (hk j))
  calc φ.Realize (x ∘ σ) ↔ (φ.relabel k).Realize (x ∘ e) := by
        rw [Formula.realize_relabel]
        exact iff_of_eq (congrArg _ (funext fun j => by simp [hk]))
    _ ↔ (φ.relabel k).Realize (x ∘ g) := hx.realize_iff _ e.strictMono hg
    _ ↔ φ.Realize (x ∘ τ) := by
        rw [Formula.realize_relabel]
        exact iff_of_eq (congrArg _ (funext fun j => by simp [hgk]))

end IsOrderIndiscernible

end OrderIndiscernibles

section SkolemAxioms

variable {L : Language.{u, v}}

variable (L) in
/-- The Skolem axiom of `L.skolem₁` for a formula $\varphi(\bar x, y)$: the sentence
$\forall \bar x\, ((\exists y\, \varphi(\bar x, y)) \to \varphi(\bar x, f_\varphi(\bar x)))$ of
`L.sum L.skolem₁`, where $f_\varphi$ is the Skolem function symbol of $\varphi$. -/
noncomputable def skolem₁Axiom {n : ℕ} (φ : L.BoundedFormula Empty (n + 1)) :
    (L.sum L.skolem₁).Sentence :=
  let ψ : (L.sum L.skolem₁).BoundedFormula Empty (n + 1) := LHom.sumInl.onBoundedFormula φ
  let f : (L.sum L.skolem₁).Term (Empty ⊕ Fin n) :=
    Term.func (Sum.inr φ : (L.sum L.skolem₁).Functions n) fun i => Term.var (Sum.inr i)
  Formula.iAlls (Fin n) (ψ.ex.toFormula.imp
    (ψ.toFormula.subst (Sum.elim Empty.elim (Fin.lastCases f fun i => Term.var (Sum.inr i)))))

variable (L) in
/-- The Skolem axioms of all formulas, as a theory in `L.sum L.skolem₁`. -/
noncomputable def skolem₁Axioms : (L.sum L.skolem₁).Theory :=
  Set.range fun p : Σ n, L.BoundedFormula Empty (n + 1) => skolem₁Axiom L p.2

/-- The one-step Skolemization of an `L`-theory `T`: the theory `T`, read in `L.sum L.skolem₁`,
together with the Skolem axioms of Mathlib's language of Skolem functions `L.skolem₁`. -/
noncomputable def Theory.withSkolem₁ (T : L.Theory) : (L.sum L.skolem₁).Theory :=
  LHom.sumInl.onTheory T ∪ L.skolem₁Axioms

variable {M : Type w} [L.Structure M] [(L.sum L.skolem₁).Structure M]
  [(LHom.sumInl : L →ᴸ L.sum L.skolem₁).IsExpansionOn M]

/-- A structure satisfies the Skolem axiom of `φ` iff the Skolem function of `φ` picks a witness
for $\exists y\, \varphi(\bar x, y)$ whenever there is one. -/
theorem realize_skolem₁Axiom {n : ℕ} (φ : L.BoundedFormula Empty (n + 1)) :
    M ⊨ skolem₁Axiom L φ ↔ ∀ xs : Fin n → M, (∃ a, φ.Realize default (Fin.snoc xs a)) →
      φ.Realize default
        (Fin.snoc xs (funMap (L := L.sum L.skolem₁) (Sum.inr φ) xs)) := by
  simp only [skolem₁Axiom, Sentence.Realize, Formula.Realize, BoundedFormula.realize_iAlls,
    BoundedFormula.realize_imp, BoundedFormula.realize_subst]
  refine forall_congr' fun xs => ?_
  rw [← Formula.Realize, ← Formula.Realize, BoundedFormula.realize_toFormula,
    BoundedFormula.realize_toFormula, BoundedFormula.realize_ex]
  simp only [LHom.realize_onBoundedFormula]
  refine imp_congr (exists_congr fun a => iff_of_eq (congrArg₂ _ (Subsingleton.elim _ _) ?_))
    (iff_of_eq (congrArg₂ _ (Subsingleton.elim _ _) ?_))
  · ext i; rfl
  · ext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Function.comp_apply, Fin.lastCases_last, Fin.snoc_last, Sum.elim_inr]
      rfl
    · simp

end SkolemAxioms

section Skolemization

variable {L : Language.{u, v}}

section

variable {M : Type w} [L.Structure M]

/-- Every nonempty model of `T`, with the Skolem functions chosen by `Classical.epsilon`, is a model
of the one-step Skolemization `T.withSkolem₁`. -/
instance Theory.withSkolem₁_model [Nonempty M] (T : L.Theory) [M ⊨ T] : M ⊨ T.withSkolem₁ := by
  refine Theory.model_iff _ |>.2 fun ψ hψ => ?_
  rcases hψ with hψ | ⟨⟨n, φ⟩, rfl⟩
  · exact (LHom.onTheory_model LHom.sumInl T).2 inferInstance |>.realize_of_mem ψ hψ
  · refine (realize_skolem₁Axiom φ).2 fun xs ⟨a, ha⟩ => ?_
    exact Classical.epsilon_spec (p := fun a => φ.Realize default (Fin.snoc xs a)) ⟨a, ha⟩

end

variable {M : Type w} [L.Structure M] [(L.sum L.skolem₁).Structure M]
  [(LHom.sumInl : L →ᴸ L.sum L.skolem₁).IsExpansionOn M]

namespace Theory

variable {T : L.Theory}

/-- A model of the one-step Skolemization of `T` is a model of `T`. -/
theorem Model.of_withSkolem₁ [h : M ⊨ T.withSkolem₁] : M ⊨ T :=
  (LHom.onTheory_model LHom.sumInl T).1 (h.mono Set.subset_union_left)

omit [L.Structure M] [(LHom.sumInl : L →ᴸ L.sum L.skolem₁).IsExpansionOn M] in
/-- A model of the one-step Skolemization of `T` satisfies the Skolem axioms. -/
theorem Model.skolem₁Axioms_of_withSkolem₁ [h : M ⊨ T.withSkolem₁] : M ⊨ L.skolem₁Axioms :=
  h.mono Set.subset_union_right

end Theory

/-- **Tarski–Vaught for Skolem hulls.** In a model of the Skolem axioms, every substructure in the
Skolem expansion `L.sum L.skolem₁` is an elementary `L`-substructure (Ramsey, Def. 5.2, defines
the Skolem hull; Ramsey, Thm. 1.3, is the Tarski–Vaught test). Mathlib's
`FirstOrder.Language.Substructure.skolem₁_reduct_isElementary` is the special case of the Skolem
functions chosen by `Classical.epsilon`; here they are any interpretation satisfying the Skolem
axioms. -/
theorem Substructure.skolem₁Axioms_reduct_isElementary [M ⊨ L.skolem₁Axioms]
    (S : (L.sum L.skolem₁).Substructure M) :
    (LHom.sumInl.substructureReduct S).IsElementary := by
  apply (LHom.sumInl.substructureReduct S).isElementary_of_exists
  intro n φ x a h
  have hax : M ⊨ skolem₁Axiom L φ :=
    Theory.realize_sentence_of_mem L.skolem₁Axioms ⟨⟨n, φ⟩, rfl⟩
  refine ⟨⟨funMap (L := L.sum L.skolem₁) (Sum.inr φ) (fun i => (x i : M)),
    S.fun_mem (Sum.inr φ) (fun i => (x i : M)) fun i => (x i).2⟩, ?_⟩
  exact (realize_skolem₁Axiom φ).1 hax _ ⟨a, h⟩

/-- The elementary `L`-substructure underlying a substructure of a model of the Skolem axioms in
the Skolem expansion `L.sum L.skolem₁`; Mathlib's
`FirstOrder.Language.Substructure.elementarySkolem₁Reduct` is the case of the Skolem functions
chosen by `Classical.epsilon`. -/
def Substructure.elementaryReductOfSkolem₁Axioms [M ⊨ L.skolem₁Axioms]
    (S : (L.sum L.skolem₁).Substructure M) : L.ElementarySubstructure M :=
  ⟨LHom.sumInl.substructureReduct S, S.skolem₁Axioms_reduct_isElementary⟩

@[simp]
theorem Substructure.coe_elementaryReductOfSkolem₁Axioms [M ⊨ L.skolem₁Axioms]
    (S : (L.sum L.skolem₁).Substructure M) :
    (S.elementaryReductOfSkolem₁Axioms : Set M) = S :=
  rfl

end Skolemization

section ExistenceFinite

variable {L : Language.{u, v}}

variable {I : Type*}

/-- The sentence `φ(c_{s 0}, …, c_{s (n-1)})` of `L[[I]]`. -/
private noncomputable def constSentence {n : ℕ} (φ : L.Formula (Fin n)) (s : Fin n → I) :
    L[[I]].Sentence :=
  ((L.lhomWithConstants I).onFormula φ).subst fun k => (L.con (s k)).term

private theorem realize_constSentence {N : Type*} [L.Structure N] [L[[I]].Structure N]
    [(L.lhomWithConstants I).IsExpansionOn N] {n : ℕ} (φ : L.Formula (Fin n)) (s : Fin n → I) :
    N ⊨ constSentence φ s ↔ φ.Realize fun k => (L.con (s k) : N) := by
  rw [constSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_subst,
    ← Formula.Realize, LHom.realize_onFormula]
  simp only [Term.realize_constants]

variable [LinearOrder I]

/-- The indiscernibility sentences for the formulas in `Φ` and increasing tuples from `J`. -/
private def indiscernibleSentences (J : Set I) (Φ : Set (Σ n, L.Formula (Fin n))) :
    L[[I]].Theory :=
  {ψ | ∃ p ∈ Φ, ∃ s t : Fin p.1 → I, StrictMono s ∧ StrictMono t ∧ range s ⊆ J ∧ range t ⊆ J ∧
    ψ = (constSentence p.2 s).iff (constSentence p.2 t)}

private theorem indiscernibleSentences_mono {J J' : Set I} {Φ Φ' : Set (Σ n, L.Formula (Fin n))}
    (hJ : J ⊆ J') (hΦ : Φ ⊆ Φ') :
    indiscernibleSentences J Φ ⊆ indiscernibleSentences J' Φ' := by
  rintro ψ ⟨p, hp, s, t, hs, ht, hsJ, htJ, rfl⟩
  exact ⟨p, hΦ hp, s, t, hs, ht, hsJ.trans hJ, htJ.trans hJ, rfl⟩

/-- The theory of an order-indiscernible sequence of constants, restricted to the indices in `J`
and the formulas in `Φ`. -/
private def indiscernibleTheory (T : L.Theory) (p : Finset I × Finset (Σ n, L.Formula (Fin n))) :
    L[[I]].Theory :=
  (L.lhomWithConstants I).onTheory T ∪ L.distinctConstantsTheory (p.1 : Set I) ∪
    indiscernibleSentences (p.1 : Set I) (p.2 : Set (Σ n, L.Formula (Fin n)))

private theorem monotone_indiscernibleTheory (T : L.Theory) :
    Monotone (indiscernibleTheory (I := I) T) := fun _ _ h =>
  union_subset_union (union_subset_union_right _
    (distinctConstantsTheory_mono (Finset.coe_subset.2 h.1)))
    (indiscernibleSentences_mono (Finset.coe_subset.2 h.1) (Finset.coe_subset.2 h.2))

/-- The finite case, by the infinite Ramsey theorem: in an infinite model, finitely many formulas
have an indiscernible sequence indexed by any finite linear order. -/
private theorem isSatisfiable_indiscernibleTheory (T : L.Theory) (M : Type*) [L.Structure M]
    [M ⊨ T] [Infinite M] (p : Finset I × Finset (Σ n, L.Formula (Fin n))) :
    (indiscernibleTheory T p).IsSatisfiable := by
  classical
  obtain ⟨J, Φ⟩ := p
  let y : ℕ ↪ M := Infinite.natEmbedding M
  obtain ⟨g, hg, -, hhom⟩ := Set.infinite_univ.exists_strictMono_homogeneous (ι := Φ)
    (fun q => q.1.1) (fun q t => decide (q.1.2.Realize (y ∘ t)))
  let e := J.orderIsoOfFin rfl
  let pos : I → ℕ := fun i => if h : i ∈ J then (e.symm ⟨i, h⟩ : ℕ) else 0
  have hpos : StrictMonoOn pos J := fun i hi j hj hij => by
    simp only [pos, Finset.mem_coe.1 hi, Finset.mem_coe.1 hj, ↓reduceDIte]
    exact e.symm.strictMono (show (⟨i, hi⟩ : J) < ⟨j, hj⟩ from hij)
  let c : I → M := fun i => y (g (pos i))
  let _ : (constantsOn I).Structure M := constantsOn.structure c
  have hc : ∀ i, (L.con i : M) = c i := fun _ => rfl
  suffices M ⊨ indiscernibleTheory T (J, Φ) from Theory.Model.isSatisfiable M
  refine Theory.model_union_iff.2 ⟨Theory.model_union_iff.2 ⟨?_, ?_⟩, ?_⟩
  · exact (LHom.onTheory_model _ _).2 inferInstance
  · refine (L.model_distinctConstantsTheory _).2 fun i hi j hj hij => ?_
    simp only [hc, c] at hij
    exact hpos.injOn hi hj (hg.injective (y.injective hij))
  · refine ⟨fun ψ hψ => ?_⟩
    obtain ⟨q, hq, s, t, hs, ht, hsJ, htJ, rfl⟩ := hψ
    have key : ∀ u : Fin q.1 → I, StrictMono u → range u ⊆ J →
        (M ⊨ constSentence q.2 u ↔ q.2.Realize (y ∘ g ∘ (pos ∘ u))) := fun u _ _ => by
      rw [realize_constSentence]
      rfl
    have hmono : ∀ u : Fin q.1 → I, StrictMono u → range u ⊆ J → StrictMono (pos ∘ u) :=
      fun u hu huJ a b hab => hpos (huJ ⟨a, rfl⟩) (huJ ⟨b, rfl⟩) (hu hab)
    obtain ⟨b, hb⟩ := hhom ⟨q, hq⟩
    rw [Sentence.realize_iff, key s hs hsJ, key t ht htJ]
    have h1 := hb _ (hmono s hs hsJ)
    have h2 := hb _ (hmono t ht htJ)
    rw [← h2] at h1
    simpa using h1

end ExistenceFinite

section Existence

variable {L : Language.{u, v}}

/-- **Existence of order indiscernibles** (Ramsey, §5, states the existence of indiscernibles in
some model of a given theory, with no index order; Marker, §5.2): if `T` has an
infinite model, then for every linear order `I` some model of `T` carries an order-indiscernible
sequence indexed by `I`. The proof combines the compactness theorem with the infinite Ramsey
theorem. -/
theorem Theory.exists_isOrderIndiscernible (T : L.Theory) (M : Type w) [L.Structure M] [M ⊨ T]
    [Infinite M] (I : Type w') [LinearOrder I] :
    ∃ (N : Theory.ModelType.{u, v, max u v w'} T) (x : I → N), L.IsOrderIndiscernible x := by
  classical
  let S : L[[I]].Theory := ⋃ p, indiscernibleTheory T p
  have hS : S.IsSatisfiable :=
    (isSatisfiable_directed_union_iff (monotone_indiscernibleTheory T).directed_le).2
      fun p => isSatisfiable_indiscernibleTheory T M p
  obtain ⟨N⟩ := hS
  have hT : (L.lhomWithConstants I).onTheory T ⊆ S := fun ψ hψ =>
    mem_iUnion.2 ⟨(∅, ∅), Or.inl (Or.inl hψ)⟩
  let _ : L.Structure N := (L.lhomWithConstants I).reduct N
  refine ⟨(N.subtheoryModel hT).reduct (L.lhomWithConstants I), fun i => (L.con i : N), ?_, ?_⟩
  · intro i j hij
    have hsub : L.distinctConstantsTheory ((({i, j} : Finset I)) : Set I) ⊆ S :=
      fun ψ hψ => mem_iUnion.2 ⟨({i, j}, ∅), Or.inl (Or.inr hψ)⟩
    have : (N : Type _) ⊨ L.distinctConstantsTheory ((({i, j} : Finset I)) : Set I) :=
      N.is_model.mono hsub
    exact (L.model_distinctConstantsTheory _).1 this (by simp) (by simp) hij
  · intro n φ s t hs ht
    have hmem : (constSentence φ s).iff (constSentence φ t) ∈ S := by
      refine mem_iUnion.2 ⟨(Finset.univ.image s ∪ Finset.univ.image t, {⟨n, φ⟩}),
        Or.inr ⟨⟨n, φ⟩, by simp, s, t, hs, ht, ?_, ?_, rfl⟩⟩
      · rintro _ ⟨k, rfl⟩; simp
      · rintro _ ⟨k, rfl⟩; simp
    have h := Theory.realize_sentence_of_mem S hmem (M := N)
    rw [Sentence.realize_iff, realize_constSentence, realize_constSentence] at h
    exact h

end Existence

section Cuts

variable {I : Type} [LinearOrder I] [WellFoundedLT I]

/-- The position of `i` relative to `X`: the elements of `X` below `i`, and those at most `i`. -/
private def cutKey (X : Set I) (i : I) : Set X × Set X :=
  ({y | (y : I) < i}, {y | (y : I) ≤ i})

/-- In a well-order there are at most `#X + ℵ₀` positions relative to `X`: each cut of `X` is
determined by its least strict upper bound in `X`, if there is one. -/
private theorem mk_range_cutKey_le (X : Set I) : #(range (cutKey X)) ≤ #X + ℵ₀ := by
  classical
  let f : Option X → Set X := fun o => o.elim univ fun y => {z | z < y}
  let g : Option X × Option X → Set X × Set X := fun o => (f o.1, f o.2)
  have hsub : range (cutKey X) ⊆ range g := by
    rintro _ ⟨i, rfl⟩
    have h1 : ∃ o, f o = {y : X | (y : I) < i} := by
      by_cases h : {y : X | i ≤ (y : I)}.Nonempty
      · refine ⟨some (wellFounded_lt.min _ h), Set.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
        · by_contra hzi
          exact WellFounded.notMem_of_lt_min (s := {y : X | i ≤ (y : I)}) (hs := h)
            (show z < wellFounded_lt.min _ h from hz) (not_lt.1 hzi)
        · exact lt_of_lt_of_le hz (wellFounded_lt.min_mem _ h)
      · refine ⟨none, Set.ext fun z => ⟨fun _ => ?_, fun _ => trivial⟩⟩
        exact not_le.1 fun hz => h ⟨z, hz⟩
    have h2 : ∃ o, f o = {y : X | (y : I) ≤ i} := by
      by_cases h : {y : X | i < (y : I)}.Nonempty
      · refine ⟨some (wellFounded_lt.min _ h), Set.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
        · by_contra hzi
          exact WellFounded.notMem_of_lt_min (s := {y : X | i < (y : I)}) (hs := h)
            (show z < wellFounded_lt.min _ h from hz) (not_le.1 hzi)
        · exact lt_of_le_of_lt hz (wellFounded_lt.min_mem _ h)
      · refine ⟨none, Set.ext fun z => ⟨fun _ => ?_, fun _ => trivial⟩⟩
        exact not_lt.1 fun hz => h ⟨z, hz⟩
    obtain ⟨o1, ho1⟩ := h1
    obtain ⟨o2, ho2⟩ := h2
    exact ⟨(o1, o2), Prod.ext ho1 ho2⟩
  calc #(range (cutKey X)) ≤ #(range g) := mk_le_mk_of_subset hsub
    _ ≤ #(Option X × Option X) := mk_range_le
    _ = (#X + 1) * (#X + 1) := by rw [mk_prod, mk_option, lift_id]
    _ ≤ (#X + ℵ₀) * (#X + ℵ₀) := by gcongr <;> exact one_le_aleph0
    _ = #X + ℵ₀ := mul_eq_self le_add_self

end Cuts

section SkolemHull

variable {L : Language.{0, 0}} {M : Type} [L.Structure M] [(L.sum L.skolem₁).Structure M]
  [(LHom.sumInl : L →ᴸ L.sum L.skolem₁).IsExpansionOn M] [M ⊨ L.skolem₁Axioms]
  {I : Type} {x : I → M}

variable (L) in
/-- The Skolem hull of a family `x` in a model of the Skolem axioms: the substructure in the
Skolem expansion `L.sum L.skolem₁` generated by the range of `x`, as an elementary
`L`-substructure (after Ramsey, Def. 5.2, which takes the hull in a full Skolem expansion). -/
noncomputable def skolem₁Hull (x : I → M) : L.ElementarySubstructure M :=
  (Substructure.closure (L.sum L.skolem₁) (range x)).elementaryReductOfSkolem₁Axioms

theorem mem_skolem₁Hull {y : M} :
    y ∈ skolem₁Hull L x ↔ y ∈ Substructure.closure (L.sum L.skolem₁) (range x) :=
  Iff.rfl

theorem range_subset_skolem₁Hull : range x ⊆ skolem₁Hull L x :=
  Substructure.subset_closure

/-- Every finite tuple from the Skolem hull of `x` is a tuple of Skolem terms evaluated at finitely
many members of `x`. -/
theorem exists_term_of_skolem₁Hull {n : ℕ} (v : Fin n → skolem₁Hull L x) :
    ∃ (m : ℕ) (t : Fin n → (L.sum L.skolem₁).Term (Fin m)) (s : Fin m → I),
      ∀ j, (v j : M) = (t j).realize (x ∘ s) := by
  classical
  have h : ∀ j, ∃ t : (L.sum L.skolem₁).Term I, t.realize x = v j := fun j => by
    obtain ⟨t, ht⟩ := Substructure.mem_closure_iff_exists_term.1 (v j).2
    refine ⟨t.relabel (rangeSplitting x), ?_⟩
    rw [Term.realize_relabel, ← ht]
    congr 1
    funext y
    exact apply_rangeSplitting x y
  choose t ht using h
  let F : Finset I := Finset.univ.biUnion fun j => (t j).varFinset
  let e := F.equivFin
  refine ⟨F.card, fun j => (t j).restrictVar fun a =>
    e ⟨a, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, a.2⟩⟩, fun i => (e.symm i : I), fun j => ?_⟩
  rw [Term.realize_restrictVar x (fun a => by simp), ht]

/-- A formula of `L` holds at Skolem terms of `x` in the Skolem hull iff the substituted formula
of the Skolem expansion holds in `M`. -/
theorem realize_skolem₁Hull_iff {β J : Type} (φ : L.Formula β) (w : β → skolem₁Hull L x)
    (u : β → (L.sum L.skolem₁).Term J) (σ : J → I)
    (hw : ∀ b, (w b : M) = (u b).realize (x ∘ σ)) :
    φ.Realize w ↔
      Formula.Realize (((LHom.sumInl : L →ᴸ L.sum L.skolem₁).onFormula φ).subst u) (x ∘ σ) := by
  rw [← (skolem₁Hull L x).subtype.map_formula,
    ← LHom.realize_onFormula (LHom.sumInl : L →ᴸ L.sum L.skolem₁), Formula.Realize,
    Formula.Realize, BoundedFormula.realize_subst]
  exact iff_of_eq (congrArg₂ _ (funext fun b => hw b) rfl)

variable [LinearOrder I] [WellFoundedLT I]

omit [WellFoundedLT I] in
/-- Tuples of Skolem terms of well-ordered indiscernibles at index tuples in the same position
relative to a support `X` of the parameters have the same type over the parameters. -/
private theorem tpOver_eq_of_cutKey (hx : (L.sum L.skolem₁).IsOrderIndiscernible x)
    [Nonempty (skolem₁Hull L x)] {A : Set (skolem₁Hull L x)} (X : Set I)
    (hA : ∀ a : A, ∃ (k : ℕ) (u : (L.sum L.skolem₁).Term (Fin k)) (r : Fin k → I),
      range r ⊆ X ∧ ((a : skolem₁Hull L x) : M) = u.realize (x ∘ r))
    {n m : ℕ} (t : Fin n → (L.sum L.skolem₁).Term (Fin m)) {s s' : Fin m → I}
    (hss' : ∀ a b, s a < s b ↔ s' a < s' b) (hcut : ∀ i, cutKey X (s i) = cutKey X (s' i))
    {v w : Fin n → skolem₁Hull L x} (hv : ∀ j, (v j : M) = (t j).realize (x ∘ s))
    (hw : ∀ j, (w j : M) = (t j).realize (x ∘ s')) :
    L.tpOver A v = L.tpOver A w := by
  choose k u r hr hu using hA
  rw [tpOver_eq_tpOver_iff]
  intro l φ a
  let U : Fin n ⊕ Fin l → (L.sum L.skolem₁).Term (Fin m ⊕ Σ i : Fin l, Fin (k (a i))) :=
    Sum.elim (fun j => (t j).relabel Sum.inl) fun i => (u (a i)).relabel fun q => Sum.inr ⟨i, q⟩
  let ρ : (Σ i : Fin l, Fin (k (a i))) → I := fun p => r (a p.1) p.2
  have hρX : ∀ p, ρ p ∈ X := fun p => hr _ ⟨p.2, rfl⟩
  have hU : ∀ (s₀ : Fin m → I) (v₀ : Fin n → skolem₁Hull L x),
      (∀ j, (v₀ j : M) = (t j).realize (x ∘ s₀)) →
      ∀ b, ((Sum.elim v₀ (Subtype.val ∘ a) b : skolem₁Hull L x) : M) =
        (U b).realize (x ∘ Sum.elim s₀ ρ) := by
    intro s₀ v₀ hv₀ b
    rcases b with j | i
    · simp only [Sum.elim_inl, U, Term.realize_relabel, hv₀]
      rfl
    · simp only [Sum.elim_inr, U, Term.realize_relabel, Function.comp_apply, hu]
      rfl
  rw [realize_skolem₁Hull_iff φ _ U (Sum.elim s ρ) (hU s v hv),
    realize_skolem₁Hull_iff φ _ U (Sum.elim s' ρ) (hU s' w hw)]
  refine hx.realize_comp_iff _ fun p q => ?_
  rcases p with a' | p <;> rcases q with b' | q
  · exact hss' a' b'
  · have := congrArg (fun c => (⟨ρ q, hρX q⟩ : X) ∈ c.2) (hcut a')
    simp only [cutKey, mem_ofPred_eq, eq_iff_iff] at this
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← not_le, ← not_le, this]
  · have := congrArg (fun c => (⟨ρ p, hρX p⟩ : X) ∈ c.1) (hcut b')
    simp only [cutKey, mem_ofPred_eq, eq_iff_iff] at this
    simpa only [Sum.elim_inl, Sum.elim_inr] using this
  · exact Iff.rfl

/-- **Few types over Skolem hulls of well-ordered indiscernibles** (Ramsey, proof of Thm. 5.3): if
`x` is a well-ordered sequence of order indiscernibles for the Skolem expansion of a countable
language, then its Skolem hull realizes at most $|A| + \aleph_0$ types of $n$-tuples over every set
`A`. -/
theorem IsOrderIndiscernible.mk_range_tpOver_skolem₁Hull_le
    (hx : (L.sum L.skolem₁).IsOrderIndiscernible x) (hL : L.card ≤ ℵ₀)
    [Nonempty (skolem₁Hull L x)] (A : Set (skolem₁Hull L x)) (n : ℕ) :
    #(range fun v : Fin n → skolem₁Hull L x => L.tpOver A v) ≤ #A + ℵ₀ := by
  classical
  have hc : ℵ₀ ≤ #A + ℵ₀ := le_add_self
  have hA : ∀ a : A, ∃ (m : ℕ) (t : (L.sum L.skolem₁).Term (Fin m)) (s : Fin m → I),
      ((a : skolem₁Hull L x) : M) = t.realize (x ∘ s) := fun a => by
    obtain ⟨m, t, s, h⟩ := exists_term_of_skolem₁Hull fun _ : Fin 1 => (a : skolem₁Hull L x)
    exact ⟨m, t 0, s, h 0⟩
  choose ma ta sa hta using hA
  let X : Set I := range fun p : Σ a : A, Fin (ma a) => sa p.1 p.2
  have hX : #X ≤ #A + ℵ₀ := by
    refine mk_range_le.trans ?_
    rw [mk_sigma]
    calc (sum fun a : A => #(Fin (ma a))) ≤ sum fun _ : A => ℵ₀ :=
          sum_le_sum _ _ fun a => (lt_aleph0_of_finite _).le
      _ = #A * ℵ₀ := sum_const' _ _
      _ ≤ (#A + ℵ₀) * (#A + ℵ₀) := mul_le_mul' le_self_add hc
      _ = #A + ℵ₀ := mul_eq_self hc
  have hA' : ∀ a : A, ∃ (k : ℕ) (u : (L.sum L.skolem₁).Term (Fin k)) (r : Fin k → I),
      range r ⊆ X ∧ ((a : skolem₁Hull L x) : M) = u.realize (x ∘ r) := fun a =>
    ⟨ma a, ta a, sa a, by rintro _ ⟨i, rfl⟩; exact ⟨⟨a, i⟩, rfl⟩, hta a⟩
  let K := range (cutKey X)
  have hK : #K ≤ #A + ℵ₀ :=
    (mk_range_cutKey_le X).trans ((add_le_add hX le_rfl).trans (add_eq_left hc hc).le)
  have hrep := fun v : Fin n → skolem₁Hull L x => exists_term_of_skolem₁Hull v
  choose mv tv sv htv using hrep
  let Sig := (Σ m : ℕ, (Fin n → (L.sum L.skolem₁).Term (Fin m)) × (Fin m → Fin m → Bool)) ×
    List K
  let sig : (Fin n → skolem₁Hull L x) → Sig := fun v =>
    (⟨mv v, tv v, fun a b => decide (sv v a < sv v b)⟩,
      List.ofFn fun i => ⟨cutKey X (sv v i), mem_range_self _⟩)
  have hsig : ∀ v w, sig v = sig w → L.tpOver A v = L.tpOver A w := by
    intro v w h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have key : ∀ (m m' : ℕ) (t : Fin n → (L.sum L.skolem₁).Term (Fin m))
        (t' : Fin n → (L.sum L.skolem₁).Term (Fin m')) (s : Fin m → I) (s' : Fin m' → I),
        (∀ j, (v j : M) = (t j).realize (x ∘ s)) → (∀ j, (w j : M) = (t' j).realize (x ∘ s')) →
        (⟨m, t, fun a b => decide (s a < s b)⟩ :
          Σ m : ℕ, (Fin n → (L.sum L.skolem₁).Term (Fin m)) × (Fin m → Fin m → Bool)) =
          ⟨m', t', fun a b => decide (s' a < s' b)⟩ →
        (List.ofFn fun i => (⟨cutKey X (s i), mem_range_self _⟩ : K)) =
          List.ofFn (fun i => (⟨cutKey X (s' i), mem_range_self _⟩ : K)) →
        L.tpOver A v = L.tpOver A w := by
      intro m m' t t' s s' hv hw e1 e2
      obtain ⟨rfl, e1⟩ := Sigma.mk.inj_iff.1 e1
      obtain ⟨rfl, e3⟩ := Prod.mk.inj (eq_of_heq e1)
      have e2 := List.ofFn_injective e2
      refine tpOver_eq_of_cutKey hx X hA' t (fun a b => ?_) (fun i => ?_) hv hw
      · simpa using congrFun (congrFun e3 a) b
      · exact congrArg Subtype.val (congrFun e2 i)
    exact key _ _ _ _ _ _ (htv v) (htv w) h1 h2
  have hcount : Countable (Σ l, (L.sum L.skolem₁).Functions l) := by
    rw [← mk_le_aleph0_iff]
    exact card_functions_sum_skolem₁_le.trans (max_le le_rfl hL)
  have hSig : #Sig ≤ #A + ℵ₀ := by
    rw [mk_prod, lift_id, lift_id]
    calc _ ≤ ℵ₀ * max ℵ₀ #K := mul_le_mul' mk_le_aleph0 (mk_list_le_max _)
      _ ≤ (#A + ℵ₀) * (#A + ℵ₀) := mul_le_mul' hc (max_le hc hK)
      _ = #A + ℵ₀ := mul_eq_self hc
  refine le_trans ?_ hSig
  refine mk_le_of_injective (f := fun p : range fun v : Fin n → skolem₁Hull L x =>
    L.tpOver A v => sig p.2.choose) fun p q hpq => Subtype.ext ?_
  rw [← p.2.choose_spec, ← q.2.choose_spec]
  exact hsig _ _ hpq

end SkolemHull

section EhrenfeuchtMostowski

/-- **Ehrenfeucht–Mostowski models with few types** (Ramsey, Thm. 5.3; Marker, §5.2): a
theory in a countable language with an infinite model has, in every infinite cardinality $\kappa$,
a model realizing at most $|A| + \aleph_0$ types of $n$-tuples over every set of parameters `A`. It
is the Skolem hull of a sequence of order indiscernibles indexed by the initial ordinal of
$\kappa$. -/
theorem Theory.exists_model_mk_range_tpOver_le {L : Language.{0, 0}} (hL : L.card ≤ ℵ₀)
    (T : L.Theory) (M : Type w) [L.Structure M] [M ⊨ T] [Infinite M] {κ : Cardinal.{0}}
    (hκ : ℵ₀ ≤ κ) :
    ∃ N : T.ModelType, #N = κ ∧ ∀ (A : Set N) (n : ℕ),
      #(range fun v : Fin n → N => L.tpOver A v) ≤ #A + ℵ₀ := by
  classical
  obtain ⟨N, x, hx⟩ :=
    Theory.exists_isOrderIndiscernible (L := L.sum L.skolem₁) T.withSkolem₁ M κ.ord.ToType
  let _ : L.Structure N := (LHom.sumInl : L →ᴸ L.sum L.skolem₁).reduct N
  have : N ⊨ L.skolem₁Axioms := Theory.Model.skolem₁Axioms_of_withSkolem₁ (T := T)
  have : N ⊨ T := Theory.Model.of_withSkolem₁ (T := T)
  have hI : #κ.ord.ToType = κ := mk_ord_toType κ
  have : Nonempty κ.ord.ToType :=
    mk_ne_zero_iff.1 (by rw [hI]; exact (aleph0_pos.trans_le hκ).ne')
  have : Nonempty (skolem₁Hull L x) :=
    ⟨⟨x (Classical.arbitrary _), range_subset_skolem₁Hull ⟨_, rfl⟩⟩⟩
  refine ⟨Theory.ModelType.of T (skolem₁Hull L x), le_antisymm ?_ ?_,
    fun A n => hx.mk_range_tpOver_skolem₁Hull_le hL A n⟩
  · have h := Substructure.lift_card_closure_le (L := L.sum L.skolem₁) (s := range x)
    simp only [lift_id] at h
    refine h.trans (max_le hκ ?_)
    have hf : #(Σ i, (L.sum L.skolem₁).Functions i) ≤ ℵ₀ :=
      card_functions_sum_skolem₁_le.trans (max_le le_rfl hL)
    calc #(range x) + #(Σ i, (L.sum L.skolem₁).Functions i) ≤ κ + κ :=
          add_le_add (mk_range_le.trans hI.le) (hf.trans hκ)
      _ = κ := add_eq_self hκ
  · calc κ = #(range x) := by rw [mk_range_eq x hx.injective, hI]
      _ ≤ _ := mk_le_mk_of_subset range_subset_skolem₁Hull

end EhrenfeuchtMostowski

end Language

end FirstOrder
