/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.ModelTheory.Skolem
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

/-!
# The language of pairs of models

For a first-order language `L`, the language of pairs $L(U)$ is `L` together with one new unary
relation symbol $U$. An `L`-elementary embedding `j : M ↪ₑ[L] N` gives the pair structure
$(N, j(M))$: the $L(U)$-structure on `N` interpreting $U$ as the range of `j`. These are the pairs
$(N, M)$ of Ramsey (REU 2010), Observation 4.4 (who writes the language $L \cup \{U\}$), and of
Marker (2002), §4.3, used in the proof of Vaught's two-cardinal theorem.

## Main definitions

The pair-specific notions live in the namespace `FirstOrder.Language.WithPred`.

* `FirstOrder.Language.withPred`: the language of pairs $L(U) = L \sqcup \{U\}$, with the
  inclusion `FirstOrder.Language.lhomWithPred : L →ᴸ L.withPred` and the symbol
  `WithPred.predRel`.
* `WithPred.predSet`: the set defined by $U$ in an $L(U)$-structure.
* `WithPred.predStructure`: interprets $U$ as a given set; with an `L`-structure it gives the pair
  structure (through `Language.sumStructure`).
* `FirstOrder.Language.BoundedFormula.relativizePred`: the relativization
  $\varphi \mapsto \varphi^U$, which relativizes the quantifiers to $U$.
* `WithPred.pairTheory`: the $L(U)$-theory saying that $U$ carries an `L`-elementary substructure
  (closure under the function symbols, and the Tarski–Vaught test).
* `WithPred.predElementarySubstructure`, `WithPred.predEmbedding`: in a model of `pairTheory`,
  the `L`-elementary substructure carried by $U$ and its inclusion.
* `WithPred.subsetPredFormula`, `WithPred.notAllPredSentence`, `WithPred.atLeastInPredFormula`:
  the $L(U)$-formulas $\varphi(N, \bar a) \subseteq U$, $\exists x\, \neg U x$ and
  "$\varphi(x, \bar a)$ has at least `k` solutions in $U$".

## Main results

* `FirstOrder.Language.BoundedFormula.realize_relativizePred`: if $U$ is the range of an
  `L`-embedding `f : M ↪[L] N`, then $N \models \varphi^U(f \circ v)$ iff
  $M \models \varphi(v)$ (after Ramsey, Observation 4.4, which relativizes differently and states
  it for an elementary submodel).
* `WithPred.model_pairTheory_iff`, `WithPred.model_pairTheory_pair`: the models of the theory of
  pairs are the $L(U)$-structures in which $U$ is closed under the functions and satisfies the
  Tarski–Vaught test; the pair structure of an elementary embedding is one. Being a model of
  `pairTheory` transfers along $L(U)$-elementary equivalence
  (`ElementarilyEquivalent.theory_model`) and to $L(U)$-elementary substructures
  (`ElementarySubstructure.theory_model`).
* `FirstOrder.Language.card_withPred_le_aleph0`: the language of pairs of a countable language is
  countable, so the downward Löwenheim–Skolem theorem gives countable elementary subpairs
  (the Löwenheim–Skolem step of Ramsey, Lemma 4.5).
* `FirstOrder.Language.Equiv.predEquiv`, `WithPred.predEquivOfRange`: an isomorphism of models
  of the theory of pairs restricts to an isomorphism of the `L`-structures carried by $U$, and an
  elementary embedding is an isomorphism onto the part carried by $U$ of its pair structure.

## References

* N. Ramsey, *Morley's Categoricity Theorem*, UChicago VIGRE REU 2010, Observation 4.4 and
  Lemma 4.5.
* D. Marker, *Model Theory: An Introduction*, Graduate Texts in Mathematics 217, Springer, 2002,
  §4.3.
-/

@[expose] public section

universe u v w w'

open Cardinal

namespace FirstOrder

namespace Language

namespace WithPred

/-- The relation symbols of `WithPred.predLanguage`: a single unary relation symbol. -/
inductive PredRel : ℕ → Type
  /-- The unary predicate symbol $U$ of the language of pairs. -/
  | pred : PredRel 1

/-- The language with no function symbols and a single unary relation symbol $U$. -/
def predLanguage : Language.{0, 0} :=
  ⟨fun _ => Empty, PredRel⟩

end WithPred

open WithPred

/-- The language of pairs $L(U)$ (Ramsey, REU 2010, Observation 4.4, writes it $L \cup \{U\}$):
`L` together with one new unary relation symbol $U$. -/
abbrev withPred (L : Language.{u, v}) : Language.{u, v} :=
  L.sum predLanguage

variable {L : Language.{u, v}}

variable (L) in
/-- The inclusion of `L` into the language of pairs $L(U)$. -/
abbrev lhomWithPred : L →ᴸ L.withPred :=
  LHom.sumInl

namespace WithPred

variable (L) in
/-- The unary relation symbol $U$ of the language of pairs $L(U)$. -/
def predRel : L.withPred.Relations 1 :=
  Sum.inr PredRel.pred

variable (L) in
/-- The subset of an $L(U)$-structure defined by the predicate $U$. -/
def predSet (N : Type w) [L.withPred.Structure N] : Set N :=
  {x | Structure.RelMap (predRel L) ![x]}

/-- The `WithPred.predLanguage`-structure interpreting $U$ as a given set `S`. Together with an
`L`-structure on `N`, this gives the $L(U)$-structure on `N` interpreting $U$ as `S`
(through `Language.sumStructure`); for `S = Set.range j` with `j : M ↪[L] N` this is the pair
structure $(N, M)$. -/
@[instance_reducible]
def predStructure {N : Type w} (S : Set N) : predLanguage.Structure N where
  funMap := fun f => Empty.elim f
  RelMap := fun {n} r xs =>
    match n, r with
    | _, PredRel.pred => xs 0 ∈ S

/-- With the structure `predStructure S`, the predicate $U$ holds exactly on `S`. -/
@[simp]
theorem mem_predSet_predStructure {N : Type w} [L.Structure N] (S : Set N) (x : N) :
    letI := predStructure S
    x ∈ predSet L N ↔ x ∈ S :=
  Iff.rfl

/-- With the structure `predStructure S`, the set defined by $U$ is `S`. -/
theorem predSet_predStructure {N : Type w} [L.Structure N] (S : Set N) :
    letI := predStructure S
    predSet L N = S :=
  rfl

/-- The $L(U)$-formula $U x_i$ asserting that the `i`-th bound variable lies in the predicate. -/
def inPred {α : Type w'} {n} (i : Fin n) : L.withPred.BoundedFormula α n :=
  (predRel L).boundedFormula₁ (Term.var (Sum.inr i))

/-- The formula `inPred i` holds at a tuple if and only if its `i`-th entry lies in $U$. -/
@[simp]
theorem realize_inPred {α : Type w'} {N : Type w} [L.withPred.Structure N] {n} (i : Fin n)
    {v : α → N} {xs : Fin n → N} :
    (inPred i : L.withPred.BoundedFormula α n).Realize v xs ↔ xs i ∈ predSet L N :=
  BoundedFormula.realize_rel₁

end WithPred

namespace BoundedFormula

variable {α : Type w'} {M : Type w} {N : Type w}

/-- The relativization $\varphi^U$ of an `L`-formula `φ` to the predicate $U$ of the language of
pairs: atomic formulas are unchanged, connectives commute with relativization, and the quantifier
$\forall x\, \psi$ becomes $\forall x\, (U x \to \psi^U)$ (so $\exists x\, \psi$ becomes
$\exists x\, (U x \land \psi^U)$ up to logical equivalence). Source: Ramsey, REU 2010,
Observation 4.4 (which also restricts the free variables of atomic formulas to $U$; the two
versions agree on tuples from $U$). -/
def relativizePred : ∀ {n}, L.BoundedFormula α n → L.withPred.BoundedFormula α n
  | _, falsum => falsum
  | _, equal t₁ t₂ => equal (L.lhomWithPred.onTerm t₁) (L.lhomWithPred.onTerm t₂)
  | _, rel R ts => rel (L.lhomWithPred.onRelation R) fun i => L.lhomWithPred.onTerm (ts i)
  | _, imp φ ψ => imp φ.relativizePred ψ.relativizePred
  | n, all φ => all (imp (inPred (Fin.last n)) φ.relativizePred)

/-- The relativization of $\bot$ is $\bot$. -/
@[simp]
theorem relativizePred_falsum {n} : (falsum : L.BoundedFormula α n).relativizePred = falsum :=
  rfl

/-- Relativization commutes with implication. -/
@[simp]
theorem relativizePred_imp {n} (φ ψ : L.BoundedFormula α n) :
    (φ.imp ψ).relativizePred = φ.relativizePred.imp ψ.relativizePred :=
  rfl

/-- Relativization commutes with negation. -/
@[simp]
theorem relativizePred_not {n} (φ : L.BoundedFormula α n) :
    φ.not.relativizePred = φ.relativizePred.not :=
  rfl

/-- The relativization of $\forall x\, \psi$ is $\forall x\, (U x \to \psi^U)$. -/
@[simp]
theorem relativizePred_all {n} (φ : L.BoundedFormula α (n + 1)) :
    φ.all.relativizePred = ((inPred (Fin.last n)).imp φ.relativizePred).all :=
  rfl

variable [L.Structure M] [L.Structure N] [L.withPred.Structure N] [L.lhomWithPred.IsExpansionOn N]

/-- The semantics of relativization: if $U$ is interpreted in `N` as the range of an
`L`-embedding `f : M ↪[L] N`, then $N \models \varphi^U(f \circ v, f \circ xs)$ if and only if
$M \models \varphi(v, xs)$. Source: Ramsey, REU 2010, Observation 4.4 (states it for an
elementary submodel $M$ of $N$). -/
theorem realize_relativizePred (f : M ↪[L] N) (hf : Set.range f = predSet L N) {n}
    (φ : L.BoundedFormula α n) (v : α → M) (xs : Fin n → M) :
    φ.relativizePred.Realize (f ∘ v) (f ∘ xs) ↔ φ.Realize v xs := by
  induction φ with
  | falsum => exact Iff.rfl
  | equal t₁ t₂ =>
    simp only [relativizePred, Realize, LHom.realize_onTerm, ← Sum.comp_elim, HomClass.realize_term,
      f.injective.eq_iff]
  | rel R ts =>
    simp only [relativizePred, Realize, LHom.realize_onTerm, ← Sum.comp_elim, HomClass.realize_term,
      LHom.map_onRelation]
    exact f.map_rel R _
  | imp φ ψ ihφ ihψ =>
    simp only [relativizePred, Realize, ihφ, ihψ]
  | all φ ih =>
    simp only [relativizePred, realize_all, realize_imp, realize_inPred, Fin.snoc_last, ← hf]
    constructor
    · intro h x
      have := h (f x)
      rw [← Fin.comp_snoc, ih] at this
      exact this ⟨x, rfl⟩
    · rintro h _ ⟨x, rfl⟩
      rw [← Fin.comp_snoc, ih]
      exact h x

end BoundedFormula

namespace BoundedFormula

variable {α : Type w'} {M : Type w} {N : Type w}
variable [L.Structure M] [L.Structure N]

/-- Relativization to a substructure: if $U$ is interpreted as the carrier of an
`L`-substructure `S` of `N`, then $\varphi^U$ holds in `N` at a tuple from `S` if and only if `φ`
holds in `S` at that tuple. -/
theorem realize_relativizePred_substructure [L.withPred.Structure N]
    [L.lhomWithPred.IsExpansionOn N] (S : L.Substructure N) (hS : (S : Set N) = predSet L N) {n}
    (φ : L.BoundedFormula α n) (v : α → S) (xs : Fin n → S) :
    φ.relativizePred.Realize (Subtype.val ∘ v) (Subtype.val ∘ xs) ↔ φ.Realize v xs :=
  realize_relativizePred S.subtype (by rw [Substructure.coe_subtype, Subtype.range_coe, hS]) φ v xs

/-- Relativization in the pair structure of an embedding `j : M ↪[L] N` ($U$ interpreted as the
range of `j`): $(N, j(M)) \models \varphi^U(j \circ v, j \circ xs)$ if and only if
$M \models \varphi(v, xs)$. -/
theorem realize_relativizePred_pair (j : M ↪[L] N) {n} (φ : L.BoundedFormula α n) (v : α → M)
    (xs : Fin n → M) :
    letI := predStructure (Set.range j)
    φ.relativizePred.Realize (j ∘ v) (j ∘ xs) ↔ φ.Realize v xs :=
  letI := predStructure (Set.range j)
  realize_relativizePred j rfl φ v xs

end BoundedFormula

namespace Formula

variable {α : Type w'} {M : Type w} {N : Type w}
variable [L.Structure M] [L.Structure N] [L.withPred.Structure N] [L.lhomWithPred.IsExpansionOn N]

/-- The relativization $\varphi^U$ of an `L`-formula to the predicate $U$
(see `BoundedFormula.relativizePred`). -/
def relativizePred (φ : L.Formula α) : L.withPred.Formula α :=
  BoundedFormula.relativizePred φ

/-- If $U$ is interpreted in `N` as the range of an `L`-embedding `f : M ↪[L] N`, then
$N \models \varphi^U(f \circ v)$ if and only if $M \models \varphi(v)$. -/
theorem realize_relativizePred (f : M ↪[L] N) (hf : Set.range f = predSet L N) (φ : L.Formula α)
    (v : α → M) : φ.relativizePred.Realize (f ∘ v) ↔ φ.Realize v := by
  rw [Formula.Realize, Formula.Realize, ← BoundedFormula.realize_relativizePred f hf φ v default]
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

end Formula

namespace Sentence

variable {M : Type w} {N : Type w}
variable [L.Structure M] [L.Structure N] [L.withPred.Structure N] [L.lhomWithPred.IsExpansionOn N]

/-- The relativization $\varphi^U$ of an `L`-sentence to the predicate $U$. -/
def relativizePred (φ : L.Sentence) : L.withPred.Sentence :=
  Formula.relativizePred φ

/-- If $U$ is interpreted in `N` as the range of an `L`-embedding `f : M ↪[L] N`, then
$N \models \varphi^U$ if and only if $M \models \varphi$. -/
theorem realize_relativizePred (f : M ↪[L] N) (hf : Set.range f = predSet L N) (φ : L.Sentence) :
    N ⊨ φ.relativizePred ↔ M ⊨ φ := by
  rw [Sentence.Realize, Sentence.Realize, ← Formula.realize_relativizePred f hf φ default]
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

end Sentence

namespace WithPred

section PairTheory

open BoundedFormula

variable (L)

/-- The $L(U)$-sentence
$\forall x_1 \dots x_n,\ (U x_1 \land \dots \land U x_n) \to U(f\, x_1 \dots x_n)$: the
predicate $U$ is closed under the function symbol `f`. -/
noncomputable def funClosedSentence {n} (f : L.Functions n) : L.withPred.Sentence :=
  alls ((BoundedFormula.iInf fun i : Fin n => inPred i).imp
    ((predRel L).boundedFormula₁ (Term.func (L.lhomWithPred.onFunction f) fun i => &i)))

/-- The Tarski–Vaught $L(U)$-sentence of an `L`-formula $\psi(\bar y, x)$:
$\forall \bar y,\ (\bigwedge_i U y_i) \to (\exists x\, \psi(\bar y, x)) \to
\exists x\, (U x \land \psi(\bar y, x))$. -/
noncomputable def tarskiVaughtSentence {n} (ψ : L.BoundedFormula Empty (n + 1)) :
    L.withPred.Sentence :=
  alls ((BoundedFormula.iInf fun i : Fin n => inPred i).imp
    ((L.lhomWithPred.onBoundedFormula ψ).ex.imp
      (inPred (Fin.last n) ⊓ L.lhomWithPred.onBoundedFormula ψ).ex))

/-- The theory of pairs: the $L(U)$-theory saying that $U$ is the universe of an
`L`-substructure (closure under every function symbol) which is `L`-elementary (the
Tarski–Vaught test for every `L`-formula). Source: Ramsey, REU 2010, Observation 4.4 (pairs
$(N, M)$ with $M$ an elementary submodel of $N$) and Theorem 1.3 (the Tarski–Vaught test); the
source does not write down this theory; Marker 2002, §4.3. -/
noncomputable def pairTheory : L.withPred.Theory :=
  (⋃ n, Set.range fun f : L.Functions n => funClosedSentence L f) ∪
    ⋃ n, Set.range fun ψ : L.BoundedFormula Empty (n + 1) => tarskiVaughtSentence L ψ

variable {L}
variable {M : Type w} {N : Type w} [L.Structure M] [L.Structure N]
variable [L.withPred.Structure N] [L.lhomWithPred.IsExpansionOn N]

/-- `funClosedSentence L f` holds if and only if $U$ is closed under `f`. -/
theorem realize_funClosedSentence {n} (f : L.Functions n) :
    N ⊨ funClosedSentence L f ↔
      ∀ xs : Fin n → N, (∀ i, xs i ∈ predSet L N) → Structure.funMap f xs ∈ predSet L N := by
  simp only [funClosedSentence, Sentence.Realize, realize_alls, realize_imp,
    realize_iInf, realize_inPred, realize_rel₁, Term.realize_func, LHom.map_onFunction]
  rfl

/-- `tarskiVaughtSentence L ψ` holds if and only if every solution of `ψ` with parameters from
$U$ has a witness in $U$. -/
theorem realize_tarskiVaughtSentence {n} (ψ : L.BoundedFormula Empty (n + 1)) :
    N ⊨ tarskiVaughtSentence L ψ ↔
      ∀ xs : Fin n → N, (∀ i, xs i ∈ predSet L N) → ∀ a : N,
        ψ.Realize default (Fin.snoc xs a) →
          ∃ b ∈ predSet L N, ψ.Realize default (Fin.snoc xs b) := by
  simp only [tarskiVaughtSentence, Sentence.Realize, realize_alls, realize_imp,
    realize_iInf, realize_inPred, realize_ex, realize_inf, LHom.realize_onBoundedFormula,
    Fin.snoc_last, forall_exists_index]

/-- An $L(U)$-structure is a model of the theory of pairs if and only if $U$ is closed under the
functions of `L` and satisfies the Tarski–Vaught test. -/
theorem model_pairTheory_iff :
    N ⊨ pairTheory L ↔
      (∀ n (f : L.Functions n) (xs : Fin n → N), (∀ i, xs i ∈ predSet L N) →
          Structure.funMap f xs ∈ predSet L N) ∧
        ∀ n (ψ : L.BoundedFormula Empty (n + 1)) (xs : Fin n → N), (∀ i, xs i ∈ predSet L N) →
          ∀ a : N, ψ.Realize default (Fin.snoc xs a) →
            ∃ b ∈ predSet L N, ψ.Realize default (Fin.snoc xs b) := by
  simp only [pairTheory, Theory.model_iff, Set.mem_union, Set.mem_iUnion, Set.mem_range]
  constructor
  · intro h
    exact ⟨fun n f => (realize_funClosedSentence f).1 (h _ (Or.inl ⟨n, f, rfl⟩)),
      fun n ψ => (realize_tarskiVaughtSentence ψ).1 (h _ (Or.inr ⟨n, ψ, rfl⟩))⟩
  · rintro ⟨h₁, h₂⟩ φ (⟨n, f, rfl⟩ | ⟨n, ψ, rfl⟩)
    · exact (realize_funClosedSentence f).2 (h₁ n f)
    · exact (realize_tarskiVaughtSentence ψ).2 (h₂ n ψ)

variable (L N) in
/-- The `L`-substructure of a model of the theory of pairs carried by the predicate $U$. -/
def predSubstructure [N ⊨ pairTheory L] : L.Substructure N where
  carrier := predSet L N
  fun_mem {_} f xs hxs := (model_pairTheory_iff.1 ‹_›).1 _ f xs hxs

/-- The carrier of `predSubstructure L N` is the set defined by $U$. -/
@[simp]
theorem coe_predSubstructure [N ⊨ pairTheory L] :
    (predSubstructure L N : Set N) = predSet L N :=
  rfl

/-- Membership in `predSubstructure L N` is membership in $U$. -/
@[simp]
theorem mem_predSubstructure [N ⊨ pairTheory L] {x : N} :
    x ∈ predSubstructure L N ↔ x ∈ predSet L N :=
  Iff.rfl

/-- In a model of the theory of pairs, the substructure carried by $U$ is elementary, by the
Tarski–Vaught test. -/
theorem isElementary_predSubstructure [N ⊨ pairTheory L] :
    (predSubstructure L N).IsElementary := by
  refine Substructure.isElementary_of_exists _ fun n ψ xs a ha => ?_
  obtain ⟨b, hb, hψ⟩ :=
    (model_pairTheory_iff.1 ‹_›).2 n ψ (Subtype.val ∘ xs) (fun i => (xs i).2) a ha
  exact ⟨⟨b, hb⟩, hψ⟩

variable (L N) in
/-- In a model of the theory of pairs, the predicate $U$ carries an `L`-elementary substructure
(the intended pairs of Ramsey, REU 2010, Observation 4.4; the source does not define the theory
of pairs). -/
def predElementarySubstructure [N ⊨ pairTheory L] : L.ElementarySubstructure N :=
  ⟨predSubstructure L N, isElementary_predSubstructure⟩

/-- The carrier of `predElementarySubstructure L N` is the set defined by $U$. -/
@[simp]
theorem coe_predElementarySubstructure [N ⊨ pairTheory L] :
    (predElementarySubstructure L N : Set N) = predSet L N :=
  rfl

/-- Membership in `predElementarySubstructure L N` is membership in $U$. -/
@[simp]
theorem mem_predElementarySubstructure [N ⊨ pairTheory L] {x : N} :
    x ∈ predElementarySubstructure L N ↔ x ∈ predSet L N :=
  Iff.rfl

variable (L N) in
/-- In a model of the theory of pairs, the inclusion of the predicate $U$ (as an `L`-structure)
is an `L`-elementary embedding. -/
def predEmbedding [N ⊨ pairTheory L] : predElementarySubstructure L N ↪ₑ[L] N :=
  (predElementarySubstructure L N).subtype

/-- `predEmbedding L N` is the inclusion map. -/
@[simp]
theorem coe_predEmbedding [N ⊨ pairTheory L] : ⇑(predEmbedding L N) = Subtype.val :=
  rfl

/-- The range of `predEmbedding L N` is the set defined by $U$. -/
theorem range_predEmbedding [N ⊨ pairTheory L] :
    Set.range (predEmbedding L N) = predSet L N := by
  rw [coe_predEmbedding, Subtype.range_coe]
  rfl

/-- If $U$ is interpreted as the range of an `L`-elementary embedding `j : M ↪ₑ[L] N`, then `N`
is a model of the theory of pairs. -/
theorem model_pairTheory_of_range (j : M ↪ₑ[L] N) (hj : Set.range j = predSet L N) :
    N ⊨ pairTheory L := by
  refine model_pairTheory_iff.2 ⟨fun n f xs hxs => ?_, fun n ψ xs hxs a ha => ?_⟩
  · rw [← hj] at hxs ⊢
    choose ys hys using hxs
    obtain rfl : j ∘ ys = xs := funext hys
    exact ⟨Structure.funMap f ys, j.map_fun f ys⟩
  · rw [← hj] at hxs
    choose ys hys using hxs
    obtain rfl : j ∘ ys = xs := funext hys
    have hex : (ψ.ex).Realize default (j ∘ ys) := realize_ex.2 ⟨a, ha⟩
    have hdef : (default : Empty → N) = j ∘ default := Subsingleton.elim _ _
    rw [hdef, j.map_boundedFormula, realize_ex] at hex
    obtain ⟨b, hb⟩ := hex
    refine ⟨j b, hj ▸ ⟨b, rfl⟩, ?_⟩
    rw [← Fin.comp_snoc, hdef, j.map_boundedFormula]
    exact hb

end PairTheory

section PairOfEmbedding

variable {M : Type w} {N : Type w} [L.Structure M] [L.Structure N]

/-- The pair structure $(N, j(M))$ of an `L`-elementary embedding `j : M ↪ₑ[L] N` is a model of
the theory of pairs. -/
theorem model_pairTheory_pair (j : M ↪ₑ[L] N) :
    letI := predStructure (Set.range j)
    N ⊨ pairTheory L :=
  letI := predStructure (Set.range j)
  model_pairTheory_of_range j rfl

end PairOfEmbedding

section PairRelativize

variable {α : Type w'} {N : Type w} [L.Structure N]
variable [L.withPred.Structure N] [L.lhomWithPred.IsExpansionOn N]

/-- In a model of the theory of pairs, an `L`-formula and its relativization to $U$ agree on
tuples from $U$, since $U$ carries an `L`-elementary substructure
(`isElementary_predSubstructure`). In particular $\varphi(U)$ is the trace on $U$ of
$\varphi(N)$. -/
theorem _root_.FirstOrder.Language.BoundedFormula.realize_relativizePred_iff [N ⊨ pairTheory L]
    {n} (φ : L.BoundedFormula α n)
    {v : α → N} {xs : Fin n → N} (hv : ∀ a, v a ∈ predSet L N)
    (hxs : ∀ i, xs i ∈ predSet L N) :
    φ.relativizePred.Realize v xs ↔ φ.Realize v xs := by
  let v' : α → predElementarySubstructure L N := fun a => ⟨v a, hv a⟩
  let xs' : Fin n → predElementarySubstructure L N := fun i => ⟨xs i, hxs i⟩
  have h₁ := BoundedFormula.realize_relativizePred (predEmbedding L N).toEmbedding
    range_predEmbedding φ v' xs'
  have h₂ := (predEmbedding L N).map_boundedFormula φ v' xs'
  exact h₁.trans h₂.symm

end PairRelativize

section Parameters

open BoundedFormula

variable {α : Type w'} {N : Type w}

/-- An `L`-formula $\varphi(x, \bar a)$ in one distinguished free variable $x$ (indexed by
`Unit`) and parameter variables $\bar a$ (indexed by `α`), with $x$ replaced by the `i`-th bound
variable. -/
def atVar (φ : L.Formula (Unit ⊕ α)) {k} (i : Fin k) : L.BoundedFormula α k :=
  (BoundedFormula.relabel (Sum.elim (fun _ => Sum.inr i) Sum.inl) φ : L.BoundedFormula α (k + 0))

/-- `atVar φ i` holds at a tuple if and only if `φ` holds with $x$ evaluated at its `i`-th entry. -/
@[simp]
theorem realize_atVar [L.Structure N] (φ : L.Formula (Unit ⊕ α)) {k} (i : Fin k)
    {v : α → N} {xs : Fin k → N} :
    (atVar φ i).Realize v xs ↔ φ.Realize (Sum.elim (fun _ => xs i) v) := by
  rw [atVar, BoundedFormula.realize_relabel, Formula.Realize]
  refine iff_of_eq (congrArg₂ _ (funext fun x => ?_) (Subsingleton.elim _ _))
  rcases x with _ | _ <;> simp

variable [L.Structure N] [L.withPred.Structure N] [L.lhomWithPred.IsExpansionOn N]

/-- The $L(U)$-formula with parameters $\bar a$ saying $\varphi(N, \bar a) \subseteq U$, i.e.
$\forall x\, (\varphi(x, \bar a) \to U x)$. -/
def subsetPredFormula (φ : L.Formula (Unit ⊕ α)) : L.withPred.Formula α :=
  ((L.lhomWithPred.onBoundedFormula (atVar φ 0)).imp (inPred 0)).all

/-- `subsetPredFormula φ` holds at $\bar a$ if and only if every solution of $\varphi(x, \bar a)$
lies in $U$. -/
@[simp]
theorem realize_subsetPredFormula (φ : L.Formula (Unit ⊕ α)) (v : α → N) :
    (subsetPredFormula φ).Realize v ↔
      ∀ x : N, φ.Realize (Sum.elim (fun _ => x) v) → x ∈ predSet L N := by
  simp only [subsetPredFormula, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, LHom.realize_onBoundedFormula, realize_atVar, realize_inPred]
  rfl

variable (L) in
/-- The $L(U)$-sentence $\exists x\, \neg U x$: the predicate $U$ is a proper subset. -/
def notAllPredSentence : L.withPred.Sentence :=
  (inPred 0).not.ex

omit [L.Structure N] [L.lhomWithPred.IsExpansionOn N] in
/-- `notAllPredSentence L` holds if and only if some element lies outside $U$. -/
@[simp]
theorem realize_notAllPredSentence : N ⊨ notAllPredSentence L ↔ ∃ x : N, x ∉ predSet L N := by
  simp only [notAllPredSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_not, realize_inPred]
  rfl

/-- The $L(U)$-formula with parameters $\bar a$ saying that $\varphi(x, \bar a)$ has at least
`k` solutions in $U$:
$\exists x_1 \dots x_k,\ \bigwedge_i (U x_i \land \varphi(x_i, \bar a)) \land
\bigwedge_{i \neq j} x_i \neq x_j$. -/
noncomputable def atLeastInPredFormula (φ : L.Formula (Unit ⊕ α)) (k : ℕ) :
    L.withPred.Formula α :=
  exs ((BoundedFormula.iInf fun i : Fin k =>
      inPred i ⊓ L.lhomWithPred.onBoundedFormula (atVar φ i)) ⊓
    BoundedFormula.iInf fun p : {p : Fin k × Fin k // p.1 ≠ p.2} =>
      ∼((&p.1.1).bdEqual (&p.1.2)))

/-- `atLeastInPredFormula φ k` holds at $\bar a$ if and only if `k` distinct elements of $U$
satisfy $\varphi(x, \bar a)$. -/
theorem realize_atLeastInPredFormula (φ : L.Formula (Unit ⊕ α)) (k : ℕ) (v : α → N) :
    (atLeastInPredFormula φ k).Realize v ↔
      ∃ xs : Fin k → N, Function.Injective xs ∧
        ∀ i, xs i ∈ predSet L N ∧ φ.Realize (Sum.elim (fun _ => xs i) v) := by
  simp only [atLeastInPredFormula, realize_exs, BoundedFormula.realize_inf,
    BoundedFormula.realize_iInf, realize_inPred, LHom.realize_onBoundedFormula, realize_atVar,
    BoundedFormula.realize_not, realize_bdEqual, Function.comp_apply, Term.realize_var,
    Sum.elim_inr, Subtype.forall, Prod.forall]
  refine exists_congr fun xs => ⟨fun ⟨h₁, h₂⟩ => ⟨fun i j hij => ?_, h₁⟩,
    fun ⟨h₁, h₂⟩ => ⟨h₂, fun i j hne h => hne (h₁ h)⟩⟩
  by_contra hne
  exact h₂ i j hne hij

/-- $\varphi(x, \bar a)$ has infinitely many solutions in $U$ if and only if all the formulas
`atLeastInPredFormula φ k` hold at $\bar a$. -/
theorem forall_realize_atLeastInPredFormula_iff (φ : L.Formula (Unit ⊕ α))
    (v : α → N) :
    (∀ k, (atLeastInPredFormula φ k).Realize v) ↔
      {x : N | x ∈ predSet L N ∧ φ.Realize (Sum.elim (fun _ => x) v)}.Infinite := by
  simp only [realize_atLeastInPredFormula]
  set S := {x : N | x ∈ predSet L N ∧ φ.Realize (Sum.elim (fun _ => x) v)}
  constructor
  · intro h hS
    have := hS.to_subtype
    obtain ⟨xs, hinj, hxs⟩ := h (Nat.card S + 1)
    have := Nat.card_le_card_of_injective (fun i => (⟨xs i, hxs i⟩ : S))
      fun i j hij => hinj (congrArg Subtype.val hij)
    simp at this
  · intro hS k
    exact ⟨fun i => hS.natEmbedding _ i, fun i j hij => Fin.val_injective
      ((hS.natEmbedding _).injective (Subtype.val_injective hij)),
      fun i => (hS.natEmbedding _ i).2⟩

end Parameters

section Transfer

variable {N : Type w} {N' : Type w'}

/-- Homomorphisms of $L(U)$-structures that reflect relations (embeddings, isomorphisms)
preserve and reflect the predicate $U$. -/
@[simp]
theorem map_mem_predSet_iff [L.withPred.Structure N] [L.withPred.Structure N'] {F : Type*}
    [FunLike F N N'] [L.withPred.StrongHomClass F N N'] (e : F) {x : N} :
    e x ∈ predSet L N' ↔ x ∈ predSet L N := by
  have h := StrongHomClass.map_rel e (predRel L) ![x]
  rw [show e ∘ ![x] = ![e x] from funext fun i => by fin_cases i; rfl] at h
  exact h

/-- In an $L(U)$-substructure, the predicate $U$ is the trace of $U$. -/
@[simp]
theorem mem_predSet_substructure [L.withPred.Structure N] (S : L.withPred.Substructure N)
    {x : S} : x ∈ predSet L S ↔ (x : N) ∈ predSet L N :=
  (map_mem_predSet_iff S.subtype).symm

/-- The language `predLanguage` has no function symbols. -/
instance (n : ℕ) : IsEmpty (predLanguage.Functions n) :=
  inferInstanceAs (IsEmpty Empty)

/-- The language `predLanguage` has countably many relation symbols. -/
instance (n : ℕ) : Countable (predLanguage.Relations n) :=
  ⟨⟨fun _ => 0, fun a b _ => by cases a; cases b; rfl⟩⟩

/-- The language `predLanguage` is countable. -/
theorem card_predLanguage_le : predLanguage.card ≤ ℵ₀ :=
  mk_le_aleph0

/-- The language of pairs of a countable language is countable. -/
theorem _root_.FirstOrder.Language.card_withPred_le_aleph0 (hL : L.card ≤ ℵ₀) :
    L.withPred.card ≤ ℵ₀ := by
  rw [card_sum]
  exact add_le_aleph0.2 ⟨lift_le_aleph0.2 hL, lift_le_aleph0.2 card_predLanguage_le⟩

end Transfer

end WithPred

section Packaging

variable {M : Type w} {N : Type w} {N' : Type w'}
variable [L.Structure M] [L.Structure N] [L.withPred.Structure N] [L.lhomWithPred.IsExpansionOn N]
variable [L.Structure N'] [L.withPred.Structure N'] [L.lhomWithPred.IsExpansionOn N']

/-- An $L(U)$-elementary embedding is an `L`-elementary embedding of the underlying
`L`-structures. -/
def ElementaryEmbedding.withPredReduct (e : N' ↪ₑ[L.withPred] N) : N' ↪ₑ[L] N where
  toFun := e
  map_formula' {n} φ x := by
    have h := e.map_formula (L.lhomWithPred.onFormula φ) x
    rwa [LHom.realize_onFormula, LHom.realize_onFormula] at h

/-- `e.withPredReduct` has the same underlying map as `e`. -/
@[simp]
theorem ElementaryEmbedding.coe_withPredReduct (e : N' ↪ₑ[L.withPred] N) :
    ⇑e.withPredReduct = e :=
  rfl

/-- An isomorphism of $L(U)$-structures is an isomorphism of the underlying `L`-structures. -/
def Equiv.withPredReduct (e : N ≃[L.withPred] N') : N ≃[L] N' where
  toEquiv := e.toEquiv
  map_fun' {n} f x := by
    have h := e.map_fun (L.lhomWithPred.onFunction f) x
    rwa [LHom.map_onFunction, LHom.map_onFunction] at h
  map_rel' {n} r x := by
    have h := e.map_rel (L.lhomWithPred.onRelation r) x
    rwa [LHom.map_onRelation, LHom.map_onRelation] at h

/-- `e.withPredReduct` has the same underlying map as `e`. -/
@[simp]
theorem Equiv.coe_withPredReduct (e : N ≃[L.withPred] N') : ⇑e.withPredReduct = e :=
  rfl

/-- An isomorphism of models of the theory of pairs restricts to an isomorphism of the
`L`-structures carried by the predicate $U$, compatible with `Equiv.withPredReduct`
(see `Equiv.coe_predEquiv_apply`). -/
def Equiv.predEquiv [N ⊨ pairTheory L] [N' ⊨ pairTheory L] (e : N ≃[L.withPred] N') :
    predElementarySubstructure L N ≃[L] predElementarySubstructure L N' where
  toEquiv := e.toEquiv.subtypeEquiv fun _ => (map_mem_predSet_iff e).symm
  map_fun' f x := Subtype.ext (e.withPredReduct.map_fun f (Subtype.val ∘ x))
  map_rel' r x := e.withPredReduct.map_rel r (Subtype.val ∘ x)

/-- `e.predEquiv` acts as `e` on the underlying elements. -/
@[simp]
theorem Equiv.coe_predEquiv_apply [N ⊨ pairTheory L] [N' ⊨ pairTheory L]
    (e : N ≃[L.withPred] N') (x : predElementarySubstructure L N) :
    (e.predEquiv x : N') = e x :=
  rfl

/-- If $U$ is interpreted as the range of an `L`-elementary embedding `j : M ↪ₑ[L] N`, then `j`
is an isomorphism from `M` onto the `L`-structure carried by $U$. -/
noncomputable def WithPred.predEquivOfRange (j : M ↪ₑ[L] N) (hj : Set.range j = predSet L N) :
    letI := model_pairTheory_of_range j hj
    M ≃[L] predElementarySubstructure L N :=
  letI := model_pairTheory_of_range j hj
  { toEquiv := Equiv.ofBijective
      (fun x => ⟨j x, by rw [mem_predElementarySubstructure, ← hj]; exact ⟨x, rfl⟩⟩)
      ⟨fun x y h => j.injective (congrArg Subtype.val h), fun y => by
        obtain ⟨x, hx⟩ : (y : N) ∈ Set.range j := hj ▸ y.2
        exact ⟨x, Subtype.ext hx⟩⟩
    map_fun' := fun f x => Subtype.ext (j.map_fun f x)
    map_rel' := fun r x => j.map_rel r x }

/-- `predEquivOfRange j hj` acts as `j` on the underlying elements. -/
theorem WithPred.coe_predEquivOfRange_apply (j : M ↪ₑ[L] N) (hj : Set.range j = predSet L N)
    (x : M) :
    letI := model_pairTheory_of_range j hj
    (predEquivOfRange j hj x : N) = j x :=
  rfl

end Packaging

end Language

end FirstOrder
