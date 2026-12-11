/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ModelTheory.Morley.Basic

/-!
# Binary trees of formulas and density of isolated types

A binary tree of formulas with parameters, each node satisfiable, each child implying its parent,
and the two children of each node contradictory, has $2^{\aleph_0}$ branches, each of which extends
to a complete type over the countably many parameters of the tree. In an $\omega$-stable theory
there is therefore no such tree, and this yields the density of isolated types over arbitrary
parameter sets.

## Main definitions

* `FirstOrder.Language.IsBinaryFormulaTree`: binary trees of formulas with parameters.

## Main results

* `FirstOrder.Language.exists_isBinaryFormulaTree_of_split`: if every formula of a family splits
  into two formulas of the family, there is a binary tree of formulas.
* `FirstOrder.Language.IsBinaryFormulaTree.exists_countable_two_pow_aleph0_le_card_typesOver`:
  the binary-tree lemma (Ramsey, proof of Theorem 3.3).
* `FirstOrder.Language.Theory.OmegaStable.not_isBinaryFormulaTree`: an $\omega$-stable theory has
  no binary tree of formulas in finitely many variables.
* `FirstOrder.Language.Theory.CompleteType.exists_typesWith_inf_nonempty`: a nonempty basic open
  set without isolated types splits (Ramsey, Lemma 2.6).
* `FirstOrder.Language.Theory.OmegaStable.exists_isIsolated_mem_typesWith`,
  `FirstOrder.Language.Theory.OmegaStable.dense_setOf_isIsolated`,
  `FirstOrder.Language.Theory.OmegaStable.exists_realize_isIsolated`: isolated types in finitely
  many variables are dense over any set of parameters in a model of an $\omega$-stable theory
  (Ramsey, Theorem 3.3).

## References

* N. Ramsey, *Morley's Categoricity Theorem*, UChicago VIGRE REU (2010), Lemma 2.6, Thm. 3.3.
* D. Marker, *Model Theory: An Introduction*, Graduate Texts in Mathematics 217 (2002), Ch. 4
  and 6.
-/

@[expose] public section

universe u v w

open Cardinal Set

namespace FirstOrder

namespace Language

/-! ### Type spaces -/

section TypeSpace

variable {L : Language.{u, v}} {α : Type*}

namespace Theory.CompleteType

variable {T : L.Theory}

/-- A conjunction lies in a complete type iff both conjuncts do. -/
theorem equivSentence_inf_mem_iff {p : T.CompleteType α} {χ ψ : L.Formula α} :
    Formula.equivSentence (χ ⊓ ψ) ∈ p ↔
      Formula.equivSentence χ ∈ p ∧ Formula.equivSentence ψ ∈ p := by
  rw [Formula.equivSentence_inf, ← mem_typesWith_iff, typesWith_inf]
  rfl

/-- A negation lies in a complete type iff the formula does not. -/
theorem equivSentence_not_mem_iff {p : T.CompleteType α} {χ : L.Formula α} :
    Formula.equivSentence χ.not ∈ p ↔ Formula.equivSentence χ ∉ p := by
  rw [Formula.equivSentence_not, not_mem_iff]

/-- A set of sentences each finite part of which lies in some complete type lies in a complete
type (the compactness theorem, in the form of the finite intersection property of the type
space). -/
theorem exists_superset_of_finite (S : L[[α]].Theory)
    (h : ∀ F : Finset L[[α]].Sentence, (↑F : Set _) ⊆ S →
      ∃ p : T.CompleteType α, (↑F : Set _) ⊆ (p : Set L[[α]].Sentence)) :
    ∃ p : T.CompleteType α, S ⊆ (p : Set L[[α]].Sentence) := by
  by_contra hS
  have hemp : {p : T.CompleteType α | S ⊆ ↑p} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun p hp => hS ⟨p, hp⟩
  rw [setOfPred_subset_eq_empty_iff, Theory.isSatisfiable_iff_isFinitelySatisfiable] at hemp
  refine hemp fun T₀ hT₀ => ?_
  classical
  obtain ⟨p, hp⟩ := h (T₀.filter (· ∈ S)) fun x hx => (Finset.mem_filter.1 hx).2
  refine p.isMaximal.1.mono fun x hx => ?_
  rcases hT₀ hx with h₁ | h₁
  · exact p.subset h₁
  · exact hp (Finset.mem_filter.2 ⟨hx, h₁⟩)

/-- A decreasing sequence of nonempty basic clopen sets of a type space has nonempty
intersection. -/
theorem nonempty_iInter_typesWith (ψ : ℕ → L[[α]].Sentence)
    (hmono : ∀ k, T.typesWith (ψ (k + 1)) ⊆ T.typesWith (ψ k))
    (hne : ∀ k, (T.typesWith (ψ k)).Nonempty) : (⋂ k, T.typesWith (ψ k)).Nonempty := by
  have hanti : Antitone fun k => T.typesWith (ψ k) := antitone_nat_of_succ_le hmono
  obtain ⟨p, hp⟩ := exists_superset_of_finite (T := T) (range ψ) fun F hF => by
    classical
    have hidx : ∀ x ∈ F, ∃ k, ψ k = x := fun x hx => hF hx
    choose! idx hidx using hidx
    obtain ⟨p, hp⟩ := hne (F.sup idx)
    refine ⟨p, fun x hx => ?_⟩
    rw [← hidx x hx]
    exact hanti (Finset.le_sup hx) hp
  exact ⟨p, mem_iInter.2 fun k => hp (mem_range_self k)⟩

/-- **Splitting a basic open set without isolated types** (Ramsey, Lemma 2.6): a nonempty basic
open set of a type space containing no isolated type splits into two nonempty basic open sets. -/
theorem exists_typesWith_inf_nonempty {φ : L[[α]].Sentence} (hne : (T.typesWith φ).Nonempty)
    (hiso : ∀ p ∈ T.typesWith φ, ¬ p.IsIsolated) :
    ∃ ψ, (T.typesWith (φ ⊓ ψ)).Nonempty ∧ (T.typesWith (φ ⊓ ∼ψ)).Nonempty := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨q, hq, hqp⟩ : ∃ q ∈ T.typesWith φ, q ≠ p := by
    by_contra h
    push Not at h
    refine hiso p hp ?_
    rw [IsIsolated, ← Set.eq_singleton_iff_unique_mem.2 ⟨hp, h⟩]
    exact CompleteType.isOpen_typesWith _
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ¬ (ψ ∈ p ↔ ψ ∈ q) := not_forall.1 fun h => hqp (SetLike.ext h).symm
  by_cases h : ψ ∈ p
  · refine ⟨ψ, ?_⟩
    simp only [typesWith_inf, typesWith_not]
    exact ⟨⟨p, hp, h⟩, q, hq, fun h' => hψ (iff_of_true h h')⟩
  · refine ⟨∼ψ, ?_⟩
    simp only [typesWith_inf, typesWith_not]
    exact ⟨⟨p, hp, h⟩, q, hq, not_not.2 (not_not.1 fun h' => hψ (iff_of_false h h'))⟩

end Theory.CompleteType

/-- The node of the full binary tree reached by following the first `k` values of `f`. -/
private def branchNode (f : ℕ → Bool) (k : ℕ) : List Bool :=
  (List.range k).map f

private theorem branchNode_succ (f : ℕ → Bool) (k : ℕ) :
    branchNode f (k + 1) = branchNode f k ++ [f k] := by
  simp [branchNode, List.range_succ]

private theorem branchNode_eq_of_lt {f g : ℕ → Bool} {k : ℕ} (h : ∀ i < k, f i = g i) :
    branchNode f k = branchNode g k :=
  List.map_congr_left fun i hi => h i (List.mem_range.1 hi)

/-- A binary tree of nonempty sets, decreasing along branches and with disjoint children, in which
every decreasing sequence of nodes has nonempty intersection, has continuum many points: each
branch has a point in the intersection of its nodes, and distinct branches give distinct points. -/
private theorem two_pow_aleph0_le_mk_of_binaryTree {X : Type*} (K : List Bool → Set X)
    (hseq : ∀ t : ℕ → List Bool, (∀ k, K (t (k + 1)) ⊆ K (t k)) → (∀ k, (K (t k)).Nonempty) →
      (⋂ k, K (t k)).Nonempty)
    (hne : ∀ σ, (K σ).Nonempty) (hmono : ∀ σ b, K (σ ++ [b]) ⊆ K σ)
    (hdisj : ∀ σ, Disjoint (K (σ ++ [false])) (K (σ ++ [true]))) :
    2 ^ ℵ₀ ≤ #X := by
  have hbr : ∀ f : ℕ → Bool, (⋂ k, K (branchNode f k)).Nonempty := fun f =>
    hseq _ (fun k => by rw [branchNode_succ]; exact hmono _ _) (fun k => hne _)
  choose p hp using hbr
  have hinj : Function.Injective p := by
    intro f g hfg
    by_contra hne'
    have hex : ∃ k, f k ≠ g k := not_forall.1 fun h => hne' (funext h)
    classical
    set k := Nat.find hex with hk
    have hlt : ∀ i < k, f i = g i := fun i hi => not_not.1 (Nat.find_min hex hi)
    have hfk : f k ≠ g k := Nat.find_spec hex
    have h1 : p f ∈ K (branchNode f k ++ [f k]) := by
      rw [← branchNode_succ]; exact mem_iInter.1 (hp f) _
    have h2 : p f ∈ K (branchNode f k ++ [g k]) := by
      rw [hfg, branchNode_eq_of_lt hlt, ← branchNode_succ]; exact mem_iInter.1 (hp g) _
    cases hf : f k <;> cases hg : g k <;> simp only [hf, hg, ne_eq, not_true_eq_false] at hfk
    · rw [hf] at h1; rw [hg] at h2
      exact (hdisj _).ne_of_mem h1 h2 rfl
    · rw [hf] at h1; rw [hg] at h2
      exact (hdisj _).ne_of_mem h2 h1 rfl
  simpa using Cardinal.lift_mk_le_lift_mk_of_injective hinj

end TypeSpace

/-! ### Formulas in a structure and the type space over a set of parameters -/

section Transfer

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {A : Set M} {α : Type*}

/-- Every formula lying in a complete type over `A` in finitely many variables is satisfiable in
`M`. -/
theorem exists_realize_of_equivSentence_mem [Finite α] {p : L.TypesOver A α}
    {χ : L[[A]].Formula α} (hp : Formula.equivSentence χ ∈ p) : ∃ v : α → M, χ.Realize v := by
  by_contra h
  push Not at h
  set x := paramData χ
  have hχx : ∀ v : α → M, x.2.1.Realize (Sum.elim v (Subtype.val ∘ x.2.2)) ↔ χ.Realize v :=
    fun v => by rw [← realize_paramFormula, realize_paramFormula_paramData]
  have hx : paramSentence x.2.1 x.2.2 ∈ p := by
    have := (mem_iff_paramSentence_paramData p (Formula.equivSentence χ)).2 hp
    rwa [_root_.Equiv.symm_apply_apply] at this
  have hnot := paramSentence_mem_of_forall_imp x.2.1 x.2.2 x.2.1.not x.2.2
    (fun v hv => ((h v) ((hχx v).1 hv)).elim) p hx
  rw [paramSentence_not, Theory.CompleteType.not_mem_iff] at hnot
  exact hnot hx

/-- Two formulas lying in a common complete type over `A` in finitely many variables are jointly
satisfiable in `M`. -/
theorem exists_realize_and_of_mem [Finite α] {p : L.TypesOver A α} {χ χ' : L[[A]].Formula α}
    (h : Formula.equivSentence χ ∈ p) (h' : Formula.equivSentence χ' ∈ p) :
    ∃ v : α → M, χ.Realize v ∧ χ'.Realize v := by
  obtain ⟨v, hv⟩ := exists_realize_of_equivSentence_mem
    (Theory.CompleteType.equivSentence_inf_mem_iff.2 ⟨h, h'⟩)
  exact ⟨v, Formula.realize_inf.1 hv⟩

/-- If `χ` implies `χ'` in `M`, then every complete type over `A` in finitely many variables
containing `χ` contains `χ'`. -/
theorem equivSentence_mem_of_forall_realize_imp [Finite α] {p : L.TypesOver A α}
    {χ χ' : L[[A]].Formula α} (himp : ∀ v : α → M, χ.Realize v → χ'.Realize v)
    (h : Formula.equivSentence χ ∈ p) : Formula.equivSentence χ' ∈ p := by
  rw [← mem_iff_paramSentence_paramData, _root_.Equiv.symm_apply_apply] at h ⊢
  refine paramSentence_mem_of_forall_imp _ _ _ _ (fun v hv => ?_) p h
  rw [← realize_paramFormula, realize_paramFormula_paramData] at hv ⊢
  exact himp v hv

/-- A formula over `A` in finitely many variables is satisfiable in `M` iff some complete type
over `A` contains it. -/
theorem exists_realize_iff_nonempty_typesWith [Finite α] [Nonempty M] {χ : L[[A]].Formula α} :
    (∃ v : α → M, χ.Realize v) ↔
      ((L[[A]].completeTheory M).typesWith (Formula.equivSentence χ)).Nonempty :=
  ⟨fun ⟨v, hv⟩ => ⟨L.tpOver A v, (Theory.CompleteType.formula_mem_typeOf
      (T := L[[A]].completeTheory M)).2 hv⟩,
    fun ⟨_, hp⟩ => exists_realize_of_equivSentence_mem hp⟩

/-- If there is a complete type over `A ⊆ M`, then `M` is nonempty. -/
private theorem nonempty_of_typesOver [Finite α] (p : L.TypesOver A α) : Nonempty M := by
  let χ : L[[A]].Formula α := Formula.iExs Unit ⊤
  have hχ : Formula.equivSentence χ ∈ p := by
    obtain ⟨N, w, rfl⟩ := Theory.exists_modelType_is_realized_in _ p
    rw [Theory.CompleteType.formula_mem_typeOf]
    simp [χ, Formula.realize_iExs]
  obtain ⟨v, hv⟩ := exists_realize_of_equivSentence_mem hχ
  obtain ⟨i, -⟩ := Formula.realize_iExs.1 hv
  exact ⟨i ()⟩

end Transfer

/-! ### Binary trees of formulas -/

section Tree

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {A : Set M} {α : Type*}

variable (M) in
/-- A *binary tree of formulas* with parameters from $A \subseteq M$, indexed by finite binary
strings (the children of `σ` being `σ ++ [false]` and `σ ++ [true]`): every node is satisfiable in
`M`, every child implies its parent in `M`, and the two children of a node are contradictory in
`M`. -/
structure IsBinaryFormulaTree (t : List Bool → L[[A]].Formula α) : Prop where
  realize : ∀ σ, ∃ v : α → M, (t σ).Realize v
  mono : ∀ σ b (v : α → M), (t (σ ++ [b])).Realize v → (t σ).Realize v
  disjoint : ∀ σ (v : α → M), (t (σ ++ [false])).Realize v → ¬ (t (σ ++ [true])).Realize v

/-- If `Q` is a nonempty family of formulas satisfiable in `M` and every formula `χ` of `Q` has a
formula `ψ` with $\chi \land \psi$ and $\chi \land \neg\psi$ both in `Q`, then there is a binary
tree of formulas. -/
theorem exists_isBinaryFormulaTree_of_split (Q : L[[A]].Formula α → Prop)
    (hQ : ∀ χ, Q χ → ∃ v : α → M, χ.Realize v) {χ₀ : L[[A]].Formula α} (h₀ : Q χ₀)
    (hsplit : ∀ χ, Q χ → ∃ ψ, Q (χ ⊓ ψ) ∧ Q (χ ⊓ ψ.not)) :
    ∃ t : List Bool → L[[A]].Formula α, IsBinaryFormulaTree M t := by
  choose! ψ hψ using hsplit
  let child : L[[A]].Formula α → Bool → L[[A]].Formula α :=
    fun χ b => bif b then χ ⊓ ψ χ else χ ⊓ (ψ χ).not
  let t : List Bool → L[[A]].Formula α := fun σ => σ.foldl child χ₀
  have ht : ∀ σ b, t (σ ++ [b]) = child (t σ) b := fun σ b => by
    simp only [t, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hQt : ∀ σ, Q (t σ) := by
    intro σ
    induction σ using List.reverseRecOn with
    | nil => exact h₀
    | append_singleton σ b ih =>
      rw [ht]
      cases b
      exacts [(hψ _ ih).2, (hψ _ ih).1]
  refine ⟨t, fun σ => hQ _ (hQt σ), fun σ b v hv => ?_, fun σ v hv hv' => ?_⟩
  · rw [ht] at hv
    cases b <;> exact (Formula.realize_inf.1 hv).1
  · rw [ht] at hv hv'
    simp only [child, Bool.cond_false, Bool.cond_true, Formula.realize_inf,
      Formula.realize_not] at hv hv'
    exact hv.2 hv'.2

/-- **The binary-tree lemma** (Ramsey, proof of Theorem 3.3): if `t` is a binary tree of formulas
with parameters from `A` in finitely many variables, then some countable $A_0 \subseteq A$ carries
at least $2^{\aleph_0}$ complete types. -/
theorem IsBinaryFormulaTree.exists_countable_two_pow_aleph0_le_card_typesOver [Finite α]
    {t : List Bool → L[[A]].Formula α} (ht : IsBinaryFormulaTree M t) :
    ∃ A₀ ⊆ A, A₀.Countable ∧ 2 ^ ℵ₀ ≤ #(L.TypesOver A₀ α) := by
  have hM : Nonempty M := by
    by_contra hM
    rw [not_nonempty_iff] at hM
    obtain ⟨v₀, h₀⟩ := ht.realize [false]
    obtain ⟨v₁, h₁⟩ := ht.realize [true]
    have hα : IsEmpty α := ⟨fun a => hM.elim (v₀ a)⟩
    exact ht.disjoint [] v₀ h₀ (Subsingleton.elim v₁ v₀ ▸ h₁)
  let x : List Bool → L.ParamFormula A α := fun σ => paramData (t σ)
  set A₀ : Set M := ⋃ σ, range (fun i => ((x σ).2.2 i : M)) with hA₀
  have hA₀A : A₀ ⊆ A := iUnion_subset fun σ => range_subset_iff.2 fun i => ((x σ).2.2 i).2
  have hA₀c : A₀.Countable := countable_iUnion fun σ => countable_range _
  let a₀ : ∀ σ, Fin (x σ).1 → A₀ := fun σ i => ⟨(x σ).2.2 i, mem_iUnion.2 ⟨σ, i, rfl⟩⟩
  let χ : List Bool → L[[A₀]].Formula α := fun σ => paramFormula (x σ).2.1 (a₀ σ)
  have hχ : ∀ σ (v : α → M), (χ σ).Realize v ↔ (t σ).Realize v := fun σ v => by
    rw [realize_paramFormula, ← realize_paramFormula_paramData (t σ) v, realize_paramFormula]
    rfl
  refine ⟨A₀, hA₀A, hA₀c, two_pow_aleph0_le_mk_of_binaryTree
    (fun σ => (L[[A₀]].completeTheory M).typesWith (Formula.equivSentence (χ σ))) ?_ ?_ ?_ ?_⟩
  · exact fun s hs hne => Theory.CompleteType.nonempty_iInter_typesWith _ hs hne
  · intro σ
    obtain ⟨v, hv⟩ := ht.realize σ
    exact ⟨L.tpOver A₀ v, (Theory.CompleteType.formula_mem_typeOf
      (T := L[[A₀]].completeTheory M)).2 ((hχ σ v).2 hv)⟩
  · intro σ b p hp
    exact equivSentence_mem_of_forall_realize_imp
      (fun v hv => (hχ σ v).2 (ht.mono σ b v ((hχ _ v).1 hv))) hp
  · refine fun σ => Set.disjoint_left.2 fun p h h' => ?_
    obtain ⟨v, hv, hv'⟩ := exists_realize_and_of_mem h h'
    exact ht.disjoint σ v ((hχ _ v).1 hv) ((hχ _ v).1 hv')

end Tree

/-! ### `ω`-stable theories -/

section OmegaStable

variable {L : Language.{0, 0}} {M : Type} [L.Structure M] {T : L.Theory} {α : Type*}

namespace Theory.OmegaStable

/-- An $\omega$-stable theory has no binary tree of formulas in finitely many variables in any of
its models (Ramsey, proof of Theorem 3.3). -/
theorem not_isBinaryFormulaTree (hT : T.OmegaStable) [M ⊨ T] {A : Set M} [Finite α]
    (t : List Bool → L[[A]].Formula α) : ¬ IsBinaryFormulaTree M t := by
  intro ht
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  have ht' : IsBinaryFormulaTree M fun σ => (t σ).relabel e := by
    refine ⟨fun σ => ?_, fun σ b v hv => ?_, fun σ v hv hv' => ?_⟩
    · obtain ⟨v, hv⟩ := ht.realize σ
      exact ⟨v ∘ e.symm, by rw [Formula.realize_relabel]; simpa [Function.comp_assoc] using hv⟩
    · rw [Formula.realize_relabel] at hv ⊢
      exact ht.mono σ b _ hv
    · rw [Formula.realize_relabel] at hv hv'
      exact ht.disjoint σ _ hv hv'
  obtain ⟨A₀, -, hA₀, hcard⟩ := ht'.exists_countable_two_pow_aleph0_le_card_typesOver
  exact (Cardinal.cantor ℵ₀).not_ge (hcard.trans (hT M A₀ hA₀ n))

/-- **Isolated types meet every basic open set** in an $\omega$-stable theory, over any set of
parameters (Ramsey, Theorem 3.3): every nonempty basic open set of the type space over `A` in
finitely many variables contains an isolated type. -/
theorem exists_isIsolated_mem_typesWith (hT : T.OmegaStable) [M ⊨ T] {A : Set M} [Finite α]
    {ψ : L[[A]][[α]].Sentence} (hψ : ((L[[A]].completeTheory M).typesWith ψ).Nonempty) :
    ∃ p ∈ (L[[A]].completeTheory M).typesWith ψ, p.IsIsolated := by
  have := nonempty_of_typesOver hψ.some
  by_contra hcon
  push Not at hcon
  set U := (L[[A]].completeTheory M).typesWith ψ
  let Q : L[[A]].Formula α → Prop := fun χ =>
    ((L[[A]].completeTheory M).typesWith (Formula.equivSentence χ)).Nonempty ∧
      (L[[A]].completeTheory M).typesWith (Formula.equivSentence χ) ⊆ U
  refine (exists_isBinaryFormulaTree_of_split Q
    (fun χ hχ => exists_realize_iff_nonempty_typesWith.2 hχ.1)
    (χ₀ := Formula.equivSentence.symm ψ) (by simpa [Q] using ⟨hψ, subset_rfl⟩) fun χ hχ => ?_).elim
    fun t ht => hT.not_isBinaryFormulaTree t ht
  obtain ⟨φ', h1, h2⟩ :=
    Theory.CompleteType.exists_typesWith_inf_nonempty hχ.1 fun p hp => hcon p (hχ.2 hp)
  have hsub : ∀ φ'', (L[[A]].completeTheory M).typesWith (Formula.equivSentence χ ⊓ φ'') ⊆ U :=
    fun φ'' => by
      rw [Theory.CompleteType.typesWith_inf]
      exact inter_subset_left.trans hχ.2
  refine ⟨Formula.equivSentence.symm φ', ?_, ?_⟩
  · simp only [Q, Formula.equivSentence_inf, _root_.Equiv.apply_symm_apply]
    exact ⟨h1, hsub _⟩
  · simp only [Q, Formula.equivSentence_inf, Formula.equivSentence_not,
      _root_.Equiv.apply_symm_apply]
    exact ⟨h2, hsub _⟩

/-- **Satisfiable formulas have realizations with isolated types**, the form of the density of
isolated types used for Tarski–Vaught arguments (Ramsey, Theorem 3.3): if `T` is $\omega$-stable,
$M \models T$ and $A \subseteq M$ is arbitrary, then every formula over `A` in finitely many
variables that is satisfiable in `M` is satisfied by a tuple whose type over `A` is isolated. -/
theorem exists_realize_isIsolated (hT : T.OmegaStable) [M ⊨ T] [Nonempty M] {A : Set M}
    [Finite α] {χ : L[[A]].Formula α} (hχ : ∃ v : α → M, χ.Realize v) :
    ∃ v : α → M, χ.Realize v ∧ (L.tpOver A v).IsIsolated := by
  obtain ⟨p, hp, hiso⟩ :=
    hT.exists_isIsolated_mem_typesWith (exists_realize_iff_nonempty_typesWith.1 hχ)
  obtain ⟨v, rfl⟩ := hiso.exists_tpOver_eq
  exact ⟨v, (Theory.CompleteType.formula_mem_typeOf (T := L[[A]].completeTheory M)).1 hp, hiso⟩

/-- **Isolated types are dense** in the type space over any set of parameters, in finitely many
variables, for an $\omega$-stable theory (Ramsey, Theorem 3.3). -/
theorem dense_setOf_isIsolated (hT : T.OmegaStable) [M ⊨ T] {A : Set M} [Finite α] :
    Dense {p : L.TypesOver A α | p.IsIsolated} := by
  refine CompleteType.isTopologicalBasis_range_typesWith.dense_iff.2 ?_
  rintro _ ⟨ψ, rfl⟩ hψ
  obtain ⟨p, hp, hiso⟩ := hT.exists_isIsolated_mem_typesWith hψ
  exact ⟨p, hp, hiso⟩

end Theory.OmegaStable

end OmegaStable

end Language

end FirstOrder
