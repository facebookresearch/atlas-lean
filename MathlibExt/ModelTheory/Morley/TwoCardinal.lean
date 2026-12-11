/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ModelTheory.Morley.Homogeneous
public import MathlibExt.ModelTheory.Morley.PairLanguage
public import MathlibExt.ModelTheory.Morley.UltraproductEmbedding

/-!
# Vaught's two-cardinal theorem

For a theory `T` in a countable language, a $(\kappa, \lambda)$-model of `T` with
$\kappa > \lambda \ge \aleph_0$ gives an $(\aleph_1, \aleph_0)$-model: a model of cardinality
$\aleph_1$ with a countably infinite definable set (Vaught's two-cardinal theorem: N. Ramsey,
*Morley's Categoricity Theorem*, UChicago VIGRE REU 2010, Theorem 4.9; D. Marker, *Model Theory:
An Introduction*, 2002, §4.3).

A $(\kappa, \lambda)$-model gives a Vaughtian pair by one application of the downward
Löwenheim–Skolem theorem (Ramsey, Lemma 4.3). The rest of the proof starts from the Vaughtian
pair and works in the language of pairs $L(U)$: the language $L$ with one new unary relation
symbol $U$, which names the smaller model. A Vaughtian pair $(N, M)$ for $\varphi(x, a)$ is first
turned into a model of the $L(U)$-theory `vaughtianPairTheory` of a parameter-free formula by
naming the parameters $a$ with new constants. Such a pair is elementarily equivalent to a
countable pair $(N, M)$ with $N$ and $M$ $\aleph_0$-homogeneous and realizing the same types
(Ramsey, Lemmas 4.6–4.8). Instead of Ramsey's $\omega$-chain of countable elementary extensions,
we use that a countably indexed ultrapower is $\aleph_1$-saturated and take a countable elementary
substructure of it, in the language of pairs, closed under witnesses for homogeneity and for
realizing types. Then $M \cong N$ by the back-and-forth method, and an elementary chain
$(N_\alpha)_{\alpha < \omega_1}$ with $(N_{\alpha+1}, N_\alpha) \cong (N, M)$ and homogeneous
limits has union of cardinality $\aleph_1$ in which $\varphi$ has only the countably many
solutions of $N_0$.

## Main results

* `FirstOrder.Language.Theory.HasTwoCardinalModel.hasVaughtianPair`: a
  $(\kappa, \lambda)$-model with $\kappa > \lambda \ge \aleph_0$ gives a Vaughtian pair
  (Ramsey, Lemma 4.3).
* `FirstOrder.Language.Theory.hasTwoCardinalModel_of_hasVaughtianPair`: a Vaughtian pair gives an
  $(\aleph_1, \aleph_0)$-model (Ramsey, proof of Theorem 4.9).
* `FirstOrder.Language.Theory.HasTwoCardinalModel.hasTwoCardinalModel_aleph_one`: **Vaught's
  two-cardinal theorem** (Ramsey, Theorem 4.9).
* `FirstOrder.Language.Theory.exists_countable_vaughtianPair`: a Vaughtian pair gives a countable
  Vaughtian pair (Ramsey, Lemma 4.5).
* `FirstOrder.Language.exists_countable_homogeneous_pair`: every nonempty model of the theory of
  pairs is elementarily equivalent to a countable pair of $\aleph_0$-homogeneous models realizing
  the same types (after Ramsey, Lemmas 4.6–4.8).
* `FirstOrder.Language.exists_card_eq_aleph_one_of_vaughtianPairTheory`: the $\omega_1$-chain
  construction.

## References

* N. Ramsey, *Morley's Categoricity Theorem*, UChicago VIGRE REU 2010, §4.
* D. Marker, *Model Theory: An Introduction*, Graduate Texts in Mathematics 217, Springer, 2002,
  §4.3.
* C. C. Chang and H. J. Keisler, *Model Theory*, 3rd ed., §6.1.
-/

@[expose] public section

universe u v w

open Cardinal Set Filter

namespace FirstOrder

namespace Language

open WithPred

/-! ### Countable closures and elementary substructures -/

/-- A countable family of finitary operations on `X` has a countable closed subset. -/
private theorem exists_countable_closed {X : Type*} {ι : Type*} [Countable ι] (ar : ι → Type*)
    (har : ∀ i, Finite (ar i)) (op : ∀ i, (ar i → X) → X) :
    ∃ S : Set X, S.Countable ∧ ∀ i (x : ar i → X), (∀ k, x k ∈ S) → op i x ∈ S := by
  let next : Set X → Set X := fun t =>
    t ∪ ⋃ i, Set.range fun x : ar i → t => op i (Subtype.val ∘ x)
  let seq : ℕ → Set X := fun k => Nat.rec (motive := fun _ => Set X) ∅ (fun _ t => next t) k
  have hseq : ∀ k, seq (k + 1) = next (seq k) := fun _ => rfl
  have hmono : Monotone seq := monotone_nat_of_le_succ fun k => by
    rw [hseq]
    exact Set.subset_union_left
  have hcount : ∀ k, (seq k).Countable := by
    intro k
    induction k with
    | zero => exact Set.countable_empty
    | succ k ih =>
      rw [hseq]
      have := ih.to_subtype
      refine ih.union (Set.countable_iUnion fun i => ?_)
      have := har i
      exact Set.countable_range fun x : ar i → seq k => op i (Subtype.val ∘ x)
  refine ⟨⋃ k, seq k, Set.countable_iUnion hcount, fun i x hx => ?_⟩
  have := har i
  choose kk hkk using fun k => Set.mem_iUnion.1 (hx k)
  obtain ⟨K, hK⟩ := Finite.bddAbove_range kk
  refine Set.mem_iUnion.2 ⟨K + 1, ?_⟩
  rw [hseq]
  exact Or.inr (Set.mem_iUnion.2 ⟨i, fun k => ⟨x k, hmono (hK ⟨k, rfl⟩) (hkk k)⟩, rfl⟩)

/-- A set containing witnesses for the Tarski–Vaught test is the carrier of an elementary
substructure. -/
private theorem exists_elementarySubstructure_of_forall_exists {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (S : Set M)
    (hS : ∀ (n : ℕ) (ψ : L.BoundedFormula Empty (n + 1)) (x : Fin n → M), (∀ i, x i ∈ S) →
      (∃ a, ψ.Realize default (Fin.snoc x a)) → ∃ b ∈ S, ψ.Realize default (Fin.snoc x b)) :
    ∃ N : L.ElementarySubstructure M, (N : Set M) = S := by
  let S' : L.Substructure M :=
    { carrier := S
      fun_mem := fun {n} f x hx => by
        obtain ⟨b, hb, hψ⟩ := hS n
          ((Term.func f fun i => Term.var (Sum.inr (Fin.castSucc i))).bdEqual
            (Term.var (Sum.inr (Fin.last n)))) x hx ⟨Structure.funMap f x, by simp⟩
        convert hb using 1
        simpa using hψ }
  refine ⟨S'.toElementarySubstructure fun n ψ x a ha => ?_, rfl⟩
  obtain ⟨b, hb, hψ⟩ := hS n ψ (Subtype.val ∘ x) (fun i => (x i).2) ⟨a, ha⟩
  exact ⟨⟨b, hb⟩, hψ⟩

/-! ### Countable homogeneous pairs -/

section HomogeneousPair

variable {K : Language.{u, v}} {P₀ : Type w} [K.withPred.Structure P₀] [Nonempty P₀]

/-- The ultrapower of `P` by the hyperfilter on $\mathbb{N}$. -/
local notation "Ult(" P ")" => Filter.Product ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)
  fun _ : ℕ => P

/-- An ultrapower of a model of the theory of pairs is a model of the theory of pairs. -/
private theorem model_pairTheory_ultrapower [P₀ ⊨ pairTheory K] : Ult(P₀) ⊨ pairTheory K :=
  (Ultraproduct.diagonalEmbedding K.withPred (hyperfilter ℕ) P₀).elementarilyEquivalent.theory_model

/-- A structure embedded elementarily in `Y` is $\aleph_0$-homogeneous if the homogeneity
witnesses for its tuples can be found inside it. -/
private theorem isAleph0Homogeneous_of_forall_exists {X Y : Type*} [K.Structure X]
    [K.Structure Y] (E : X ↪ₑ[K] Y)
    (h : ∀ (m : ℕ) (a b : Fin m → X) (c : X), K.SameType (E ∘ a) (E ∘ b) → ∃ d : X,
      K.SameType (Sum.elim (E ∘ a) fun _ : Unit => E c) (Sum.elim (E ∘ b) fun _ : Unit => E d)) :
    K.IsAleph0Homogeneous X := by
  intro m a b hab c
  obtain ⟨d, hd⟩ := h m a b c (E.sameType_comp_iff.2 hab)
  refine ⟨d, SameType.snoc_of_elim ?_⟩
  rw [← E.sameType_comp_iff, Sum.comp_elim, Sum.comp_elim]
  exact hd

variable [Countable K.Symbols] [K.Structure Ult(P₀)] [K.lhomWithPred.IsExpansionOn Ult(P₀)]

/-- In an ultrapower of a pair, if `a` and `b` have the same `L`-type, every `c` has a partner `d`
such that `(a, c)` and `(b, d)` have the same `L`-type (Ramsey, REU 2010, Lemma 4.7). -/
private theorem exists_sameType_elim_ultrapower {m : ℕ} {a b : Fin m → Ult(P₀)}
    (hab : K.SameType a b) (c : Ult(P₀)) :
    ∃ d : Ult(P₀), K.SameType (Sum.elim a fun _ : Unit => c) (Sum.elim b fun _ : Unit => d) := by
  obtain ⟨d, -, hd⟩ := Ultraproduct.exists_forall_realize_onFormula_iff K.lhomWithPred a b
    (fun _ : Unit => c) ⊤ fun F hF => by
      obtain ⟨d, hd⟩ := hab.exists_forall_realize (fun _ : Unit => c) F
        fun ψ hψ => (LHom.realize_onFormula _ ψ).1 (hF ψ hψ)
      exact ⟨d, by simp, fun ψ hψ => (LHom.realize_onFormula _ ψ).2 (hd ψ hψ)⟩
  exact ⟨d (), fun ψ => by
    have := hd ψ
    rwa [LHom.realize_onFormula, LHom.realize_onFormula] at this⟩

/-- In an ultrapower of a pair $(N, M)$, if the tuples `a` and `b` from `M` have the same
`L`-type, every `c ∈ M` has a partner `d ∈ M` such that `(a, c)` and `(b, d)` have the same
`L`-type (Ramsey, REU 2010, Lemma 4.6). -/
private theorem exists_sameType_elim_mem_predSet_ultrapower [P₀ ⊨ pairTheory K] {m : ℕ}
    {a b : Fin m → Ult(P₀)} (ha : ∀ i, a i ∈ predSet K Ult(P₀))
    (hb : ∀ i, b i ∈ predSet K Ult(P₀)) (hab : K.SameType a b) {c : Ult(P₀)}
    (hc : c ∈ predSet K Ult(P₀)) :
    ∃ d ∈ predSet K Ult(P₀),
      K.SameType (Sum.elim a fun _ : Unit => c) (Sum.elim b fun _ : Unit => d) := by
  have := model_pairTheory_ultrapower (K := K) (P₀ := P₀)
  let E := predEmbedding K Ult(P₀)
  let a' : Fin m → predElementarySubstructure K Ult(P₀) := fun i => ⟨a i, ha i⟩
  let b' : Fin m → predElementarySubstructure K Ult(P₀) := fun i => ⟨b i, hb i⟩
  let c' : predElementarySubstructure K Ult(P₀) := ⟨c, hc⟩
  have hab' : K.SameType a' b' := ((E.sameType a').trans hab).trans (E.sameType b').symm
  obtain ⟨d, hdU, hd⟩ := Ultraproduct.exists_forall_realize_onFormula_iff K.lhomWithPred a b
    (fun _ : Unit => c) ((predRel K).formula₁ (Term.var ())) fun F hF => by
      obtain ⟨d, hd⟩ := hab'.exists_forall_realize (fun _ : Unit => c') F fun ψ hψ => by
        have := (LHom.realize_onFormula _ ψ).1 (hF ψ hψ)
        rw [← E.map_formula]
        convert this using 2
        funext v
        cases v <;> rfl
      refine ⟨fun u => (d u : Ult(P₀)), ?_, fun ψ hψ => ?_⟩
      · rw [Formula.realize_rel₁]
        exact (d ()).2
      · rw [LHom.realize_onFormula]
        have := (E.map_formula ψ (Sum.elim b' d)).2 (hd ψ hψ)
        convert this using 2
        funext v
        cases v <;> rfl
  refine ⟨d (), ?_, fun ψ => ?_⟩
  · rw [Formula.realize_rel₁] at hdU
    exact hdU
  · have := hd ψ
    rwa [LHom.realize_onFormula, LHom.realize_onFormula] at this

/-- In an ultrapower of a pair $(N, M)$, every type realized in `N` is realized in `M` (Ramsey,
REU 2010, Lemma 4.6). -/
private theorem exists_sameType_mem_predSet_ultrapower [P₀ ⊨ pairTheory K] {m : ℕ}
    (a : Fin m → Ult(P₀)) :
    ∃ d : Fin m → Ult(P₀), (∀ i, d i ∈ predSet K Ult(P₀)) ∧ K.SameType a d := by
  have := model_pairTheory_ultrapower (K := K) (P₀ := P₀)
  let E := predEmbedding K Ult(P₀)
  have h₀ : K.SameType (Empty.elim : Empty → Ult(P₀))
      (Empty.elim : Empty → predElementarySubstructure K Ult(P₀)) := by
    have := (E.sameType (Empty.elim : Empty → predElementarySubstructure K Ult(P₀))).symm
    convert this using 1
  obtain ⟨d, hdU, hd⟩ := Ultraproduct.exists_forall_realize_onFormula_iff K.lhomWithPred
    Empty.elim Empty.elim a (Formula.iInf fun i : Fin m => (predRel K).formula₁ (Term.var i))
    fun F hF => by
      obtain ⟨d, hd⟩ := h₀.exists_forall_realize a F
        fun ψ hψ => (LHom.realize_onFormula _ ψ).1 (hF ψ hψ)
      refine ⟨fun i => (d i : Ult(P₀)), Formula.realize_iInf.2 fun i => ?_, fun ψ hψ => ?_⟩
      · rw [Formula.realize_rel₁]
        exact (d i).2
      · rw [LHom.realize_onFormula]
        have := (E.map_formula ψ (Sum.elim Empty.elim d)).2 (hd ψ hψ)
        convert this using 2
        funext v
        cases v with
        | inl x => exact x.elim
        | inr => rfl
  refine ⟨d, fun i => ?_, ?_⟩
  · have := Formula.realize_iInf.1 hdU i
    rw [Formula.realize_rel₁] at this
    exact this
  · have h : K.SameType (Sum.elim (Empty.elim : Empty → Ult(P₀)) a) (Sum.elim Empty.elim d) :=
      fun ψ => by
        have := hd ψ
        rwa [LHom.realize_onFormula, LHom.realize_onFormula] at this
    exact h.comp Sum.inr

omit [Countable K.Symbols] [K.Structure Ult(P₀)] [K.lhomWithPred.IsExpansionOn Ult(P₀)] in
/-- **Countable homogeneous pairs** (Ramsey, REU 2010, Lemmas 4.6–4.8): for a countable
language, every nonempty model `P₀` of the theory of pairs is elementarily equivalent, in the
language of pairs, to a countable pair $(N, M)$ in which `N` and `M` are $\aleph_0$-homogeneous
and realize the same types. Ramsey states this for a countable pair $(N_0, M_0)$, with an
elementary extension of it; the source does not state it for an arbitrary model `P₀`. -/
theorem exists_countable_homogeneous_pair (hK : K.card ≤ ℵ₀) (P₀ : Type w)
    [K.withPred.Structure P₀] [Nonempty P₀] [P₀ ⊨ pairTheory K] :
    ∃ (N : Type w) (_ : K.Structure N) (_ : K.withPred.Structure N)
      (_ : K.lhomWithPred.IsExpansionOn N) (_ : N ⊨ pairTheory K),
      Countable N ∧ K.withPred.ElementarilyEquivalent N P₀ ∧ K.IsAleph0Homogeneous N ∧
        K.IsAleph0Homogeneous (predElementarySubstructure K N) ∧
        ∀ n, K.realizedFormulaTypes N n =
          K.realizedFormulaTypes (predElementarySubstructure K N) n := by
  classical
  have : Countable K.Symbols := Cardinal.mk_le_aleph0_iff.1 hK
  have : Countable K.withPred.Symbols :=
    Cardinal.mk_le_aleph0_iff.1 (card_withPred_le_aleph0 hK)
  have : ∀ n, Countable (K.withPred.BoundedFormula Empty (n + 1)) := fun n =>
    (sigma_mk_injective (β := fun k => K.withPred.BoundedFormula Empty k)).countable
  let _ : K.Structure Ult(P₀) := K.lhomWithPred.reduct _
  have hP : Ult(P₀) ⊨ pairTheory K := model_pairTheory_ultrapower
  let U := predSet K Ult(P₀)
  -- the witnesses: for the Tarski–Vaught test, for the homogeneity of `N` and of `M`, and for
  -- the realization in `M` of the types realized in `N`
  let ι := (Σ n, K.withPred.BoundedFormula Empty (n + 1)) ⊕ ℕ ⊕ ℕ ⊕ (Σ m, Fin m)
  let ar : ι → Type := Sum.elim (fun t => Fin t.1) (Sum.elim (fun m => Fin m ⊕ Fin m ⊕ Unit)
    (Sum.elim (fun m => Fin m ⊕ Fin m ⊕ Unit) fun t => Fin t.1))
  let hom : ∀ m, (Fin m ⊕ Fin m ⊕ Unit → Ult(P₀)) → (Ult(P₀) → Prop) → Ult(P₀) :=
    fun m x Q => Classical.epsilon fun d => Q d ∧
      K.SameType (Sum.elim (x ∘ Sum.inl) fun _ : Unit => x (Sum.inr (Sum.inr ())))
        (Sum.elim (x ∘ Sum.inr ∘ Sum.inl) fun _ : Unit => d)
  let op : ∀ i, (ar i → Ult(P₀)) → Ult(P₀) := fun i => match i with
    | Sum.inl t => fun x => Classical.epsilon fun y => t.2.Realize default (Fin.snoc x y)
    | Sum.inr (Sum.inl m) => fun x => hom m x fun _ => True
    | Sum.inr (Sum.inr (Sum.inl m)) => fun x => hom m x (· ∈ U)
    | Sum.inr (Sum.inr (Sum.inr t)) => fun x => Classical.epsilon (fun d : Fin t.1 → Ult(P₀) =>
        (∀ i, d i ∈ U) ∧ K.SameType x d) t.2
  obtain ⟨S, hSc, hS⟩ := exists_countable_closed ar
    (fun i => by
      rcases i with t | m | m | t <;> simp only [ar, Sum.elim_inl, Sum.elim_inr] <;> infer_instance)
    op
  obtain ⟨N, hN⟩ := exists_elementarySubstructure_of_forall_exists S
    fun n ψ x hx ha => ⟨_, hS (Sum.inl ⟨n, ψ⟩) x hx, Classical.epsilon_spec ha⟩
  have hSN : ∀ y ∈ S, y ∈ N := fun y hy => by rwa [← SetLike.mem_coe, hN]
  have hNS : ∀ x : N, (x : Ult(P₀)) ∈ S := fun x => by rw [← hN]; exact x.2
  let _ : K.Structure N := K.lhomWithPred.reduct N
  let E : N ↪ₑ[K] Ult(P₀) := N.subtype.withPredReduct
  let E₂ : predElementarySubstructure K N ↪ₑ[K] Ult(P₀) := E.comp (predEmbedding K N)
  have hU : ∀ x : predElementarySubstructure K N, E₂ x ∈ U := fun x =>
    (map_mem_predSet_iff N.subtype).2 x.2
  have hx : ∀ {X : Type w} (f : X → Ult(P₀)), (∀ x, f x ∈ S) → ∀ {m} (a b : Fin m → X) (c : X)
      (k : Fin m ⊕ Fin m ⊕ Unit), Sum.elim (f ∘ a) (Sum.elim (f ∘ b) fun _ => f c) k ∈ S := by
    rintro X f hf m a b c (k | k | k) <;> exact hf _
  refine ⟨N, inferInstance, inferInstance, inferInstance, inferInstance,
    by rw [← hN] at hSc; exact hSc.to_subtype,
    N.elementarilyEquivalent.trans
      (Ultraproduct.diagonalEmbedding K.withPred (hyperfilter ℕ) P₀).elementarilyEquivalent.symm,
    isAleph0Homogeneous_of_forall_exists E fun m a b c hab => ?_,
    isAleph0Homogeneous_of_forall_exists E₂ fun m a b c hab => ?_, fun n => ?_⟩
  · -- `N` is homogeneous
    obtain ⟨d, hd⟩ := exists_sameType_elim_ultrapower hab (E c)
    exact ⟨⟨_, hSN _ (hS (Sum.inr (Sum.inl m)) _ (hx E hNS a b c))⟩,
      (Classical.epsilon_spec (p := fun d => True ∧ K.SameType (Sum.elim (E ∘ a) fun _ => E c)
        (Sum.elim (E ∘ b) fun _ => d)) ⟨d, trivial, hd⟩).2⟩
  · -- `M` is homogeneous
    obtain ⟨d, hdU, hd⟩ := exists_sameType_elim_mem_predSet_ultrapower (fun i => hU (a i))
      (fun i => hU (b i)) hab (hU c)
    have hw := Classical.epsilon_spec (p := fun d => d ∈ U ∧
      K.SameType (Sum.elim (E₂ ∘ a) fun _ => E₂ c) (Sum.elim (E₂ ∘ b) fun _ => d)) ⟨d, hdU, hd⟩
    exact ⟨⟨⟨_, hSN _ (hS (Sum.inr (Sum.inr (Sum.inl m))) _ (hx E₂ (fun x => hNS _) a b c))⟩,
      (map_mem_predSet_iff N.subtype).1 hw.1⟩, hw.2⟩
  · -- `N` and `M` realize the same types
    refine le_antisymm (realizedFormulaTypes_subset_iff.2 fun a => ?_)
      ((predEmbedding K N).realizedFormulaTypes_subset n)
    have hD := Classical.epsilon_spec (p := fun d : Fin n → Ult(P₀) =>
      (∀ i, d i ∈ U) ∧ K.SameType (E ∘ a) d) (exists_sameType_mem_predSet_ultrapower (E ∘ a))
    let d : Fin n → predElementarySubstructure K N := fun i =>
      ⟨⟨_, hSN _ (hS (Sum.inr (Sum.inr (Sum.inr ⟨n, i⟩))) (E ∘ a) fun k => hNS (a k))⟩,
        (map_mem_predSet_iff N.subtype).1 (hD.1 i)⟩
    exact ⟨d, ((E.sameType a).trans hD.2).trans (E₂.sameType d).symm⟩

end HomogeneousPair

/-! ### The theory of Vaughtian pairs -/

section VaughtianPairTheory

variable {K : Language.{u, v}}

variable (K) in
/-- The theory of Vaughtian pairs for the formula $\varphi(x)$ (Ramsey, REU 2010, proof of
Lemma 4.5), in the language of pairs `K.withPred`: the language `K` with one new unary relation
symbol $U$. Its models are the structures in which $U$ carries an elementary substructure, $U$ is
proper, $\varphi$ has no solutions outside $U$, and $\varphi$ has infinitely many solutions in
$U$. -/
noncomputable def vaughtianPairTheory (φ : K.Formula Unit) : K.withPred.Theory :=
  pairTheory K ∪
    {notAllPredSentence K, subsetPredFormula (φ.relabel Sum.inl : K.Formula (Unit ⊕ Empty))} ∪
    Set.range fun k : ℕ => atLeastInPredFormula (φ.relabel Sum.inl : K.Formula (Unit ⊕ Empty)) k

/-- A structure in the language of pairs is a model of `vaughtianPairTheory K φ` iff it is a
model of the theory of pairs, the predicate $U$ is proper, every solution of $\varphi$ lies in $U$,
and $\varphi$ has infinitely many solutions in $U$. -/
theorem model_vaughtianPairTheory_iff {N : Type w} [K.Structure N] [K.withPred.Structure N]
    [K.lhomWithPred.IsExpansionOn N] {φ : K.Formula Unit} :
    N ⊨ K.vaughtianPairTheory φ ↔ N ⊨ pairTheory K ∧ (∃ x : N, x ∉ predSet K N) ∧
      (∀ x : N, φ.Realize (fun _ => x) → x ∈ predSet K N) ∧
        {x : N | x ∈ predSet K N ∧ φ.Realize fun _ => x}.Infinite := by
  have key : ∀ x : N, (φ.relabel Sum.inl : K.Formula (Unit ⊕ Empty)).Realize
      (Sum.elim (fun _ => x) default) ↔ φ.Realize fun _ => x := fun x => by
    rw [Formula.realize_relabel, Sum.elim_comp_inl]
  have h₁ : N ⊨ subsetPredFormula (φ.relabel Sum.inl : K.Formula (Unit ⊕ Empty)) ↔
      ∀ x : N, φ.Realize (fun _ => x) → x ∈ predSet K N := by
    rw [Sentence.Realize, realize_subsetPredFormula]
    simp only [key]
  have h₂ : (N ⊨ Set.range fun k : ℕ =>
      atLeastInPredFormula (φ.relabel Sum.inl : K.Formula (Unit ⊕ Empty)) k) ↔
      {x : N | x ∈ predSet K N ∧ φ.Realize fun _ => x}.Infinite := by
    rw [Theory.model_iff]
    simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff, Sentence.Realize]
    rw [forall_realize_atLeastInPredFormula_iff]
    simp only [key]
  simp only [vaughtianPairTheory, Theory.model_union_iff, Theory.model_insert_iff,
    Theory.model_singleton_iff, realize_notAllPredSentence, h₁, h₂, and_assoc]

end VaughtianPairTheory

/-! ### The $\omega_1$-chain -/

section Vaught

variable {K : Language.{0, 0}}

/-- The invariant of the $\omega_1$-chain in the proof of Vaught's two-cardinal theorem: a countable
nonempty $\aleph_0$-homogeneous structure realizing the same types as `M`. -/
private def VaughtInv (K : Language.{0, 0}) (M : Type) [K.Structure M] (X : Type)
    [K.Structure X] : Prop :=
  Countable X ∧ Nonempty X ∧ K.IsAleph0Homogeneous X ∧
    ∀ n, K.realizedFormulaTypes X n = K.realizedFormulaTypes M n

private theorem VaughtInv.of_equiv {M X Y : Type} [K.Structure M] [K.Structure X]
    [K.Structure Y] (h : VaughtInv K M X) (e : X ≃[K] Y) : VaughtInv K M Y := by
  obtain ⟨h₁, ⟨x⟩, h₃, h₄⟩ := h
  exact ⟨e.toEquiv.countable_iff.1 h₁, ⟨e x⟩, h₃.of_equiv e,
    fun n => (e.realizedFormulaTypes_eq n).symm.trans (h₄ n)⟩

private theorem VaughtInv.of_isUnion {M : Type} [K.Structure M] {J : Type} [Preorder J]
    [IsDirectedOrder J] [Nonempty J] [Countable J] {C : ElementaryChain.{0, 0, 0} K J}
    {P : Type} [K.Structure P] {g : ∀ j, C.obj j ↪[K] P} (hg : C.IsUnion g)
    (h : ∀ j, VaughtInv K M (C.obj j)) : VaughtInv K M P := by
  have : ∀ j, Countable (C.obj j) := fun j => (h j).1
  have hsurj : Function.Surjective fun x : Σ j, C.obj j => g x.1 x.2 := fun x => by
    obtain ⟨j, y, rfl⟩ := hg.cover x
    exact ⟨⟨j, y⟩, rfl⟩
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨x⟩ := (h j).2.1
  exact ⟨hsurj.countable, ⟨g j x⟩, hg.isAleph0Homogeneous fun j => (h j).2.2.1,
    fun n => hg.realizedFormulaTypes_eq fun j => (h j).2.2.2 n⟩

/-- A structure satisfying the invariant is isomorphic to `M` (Ramsey, Theorem 3.7). -/
private noncomputable def VaughtInv.equiv {M X : Type} [K.Structure M] [K.Structure X]
    (h : VaughtInv K M X) (hM : VaughtInv K M M) : X ≃[K] M :=
  haveI := h.1
  haveI := h.2.1
  haveI := hM.1
  haveI := hM.2.1
  (h.2.2.1.nonempty_equiv hM.2.2.1 h.2.2.2).some

/-- Every proper initial segment of $\omega_1$ is countable. -/
private theorem countable_Iio_omega_one (i : (Ordinal.omega.{0} 1).ToType) :
    Countable (Set.Iio i) := by
  have h := mk_Iio_lt i (by rw [mk_toType, Ordinal.card_omega, ord_aleph, Ordinal.type_toType])
  rw [mk_toType, Ordinal.card_omega, lt_aleph_one_iff] at h
  exact mk_le_aleph0_iff.1 h

private instance : Nonempty (Ordinal.omega.{0} 1).ToType :=
  mk_ne_zero_iff.1 (by rw [mk_toType, Ordinal.card_omega]; exact (aleph_pos 1).ne')

variable {N : Type} [K.Structure N] [K.withPred.Structure N] [K.lhomWithPred.IsExpansionOn N]
  [N ⊨ pairTheory K]

/-- The $\omega_1$-chain in the proof of Vaught's two-cardinal theorem, for a countable pair
$(N, M)$ of $\aleph_0$-homogeneous models realizing the same types: it starts at `M`, and its
successor step identifies the current stage with `M` (Ramsey, Theorem 3.7) and extends it to
`N`. -/
private noncomputable def vaughtSpec
    (HM : VaughtInv K (predElementarySubstructure K N) (predElementarySubstructure K N))
    (HN : VaughtInv K (predElementarySubstructure K N) N) :
    ElementaryChain.InvariantSpec K (Ordinal.omega.{0} 1).ToType where
  Inv X := VaughtInv K (predElementarySubstructure K N) X
  κ := ℵ₁
  start := CategoryTheory.Bundled.of (predElementarySubstructure K N)
  start_inv := HM
  step _ X h := ⟨CategoryTheory.Bundled.of N,
    (predEmbedding K N).comp (VaughtInv.equiv h HM).toElementaryEmbedding⟩
  step_inv _ _ _ := HN
  aleph0_le := aleph0_lt_aleph_one.le
  card_index_le := by rw [mk_toType, Ordinal.card_omega]
  card_start_le := (mk_le_aleph0_iff.2 HM.1).trans aleph0_lt_aleph_one.le
  card_step_le _ _ _ _ := (mk_le_aleph0_iff.2 HN.1).trans aleph0_lt_aleph_one.le

/-- Every stage of the $\omega_1$-chain satisfies the invariant: limits of $\aleph_0$-homogeneous
models realizing the same types as `M` are again such models. -/
private theorem vaughtSpec_inv
    (HM : VaughtInv K (predElementarySubstructure K N) (predElementarySubstructure K N))
    (HN : VaughtInv K (predElementarySubstructure K N) N) (i : (Ordinal.omega.{0} 1).ToType) :
    VaughtInv K (predElementarySubstructure K N)
      ((vaughtSpec (K := K) (N := N) HM HN).toTransfiniteSpec.build.obj i) :=
  (vaughtSpec (K := K) (N := N) HM HN).build_inv (fun e h => h.of_equiv e) (fun i hi ih => by
    obtain ⟨j₀, hj₀⟩ := not_isMin_iff.1 hi.1
    have : Nonempty {j // j < i} := ⟨⟨j₀, hj₀⟩⟩
    have : Countable {j // j < i} := countable_Iio_omega_one i
    exact VaughtInv.of_isUnion
      ((vaughtSpec (K := K) (N := N) HM HN).toTransfiniteSpec.build_isContinuous.isUnion hi)
      fun j => ih j.1 j.2) i

/-- The successor steps of the $\omega_1$-chain are proper, as $M \neq N$. -/
private theorem vaughtSpec_not_surjective
    (HM : VaughtInv K (predElementarySubstructure K N) (predElementarySubstructure K N))
    (HN : VaughtInv K (predElementarySubstructure K N) N) (hx₀ : ∃ x : N, x ∉ predSet K N)
    (i : (Ordinal.omega.{0} 1).ToType) :
    ¬ Function.Surjective ((vaughtSpec (K := K) (N := N) HM HN).toTransfiniteSpec.build.map i
      (Order.succ i) (Order.le_succ i)) := by
  have : NoMaxOrder (Ordinal.omega.{0} 1).ToType := Ordinal.noMaxOrder_omega_one_toType
  rw [(vaughtSpec (K := K) (N := N) HM HN).build_map_surjective_iff (Order.covBy_succ i)
    (vaughtSpec_inv HM HN i)]
  intro hs
  obtain ⟨x₀, hx₀⟩ := hx₀
  obtain ⟨y, hy⟩ := hs x₀
  apply hx₀
  rw [← hy]
  exact ((vaughtSpec_inv HM HN i).equiv HM y).2

/-- If `φ` has no solutions in `N` outside `M`, then the union of the $\omega_1$-chain has no
solutions of `φ` outside the first stage. -/
private theorem vaughtSpec_mem_range
    (HM : VaughtInv K (predElementarySubstructure K N) (predElementarySubstructure K N))
    (HN : VaughtInv K (predElementarySubstructure K N) N) {φ : K.Formula Unit}
    (hφU : ∀ x : N, φ.Realize (fun _ => x) → x ∈ predSet K N)
    (i₀ : (Ordinal.omega.{0} 1).ToType)
    (z : (vaughtSpec (K := K) (N := N) HM HN).toTransfiniteSpec.limit) (hz : φ.Realize fun _ => z) :
    z ∈ range ((vaughtSpec (K := K) (N := N) HM HN).toTransfiniteSpec.toLimit i₀) := by
  let I := vaughtSpec (K := K) (N := N) HM HN
  let φ' : K.Formula (Unit ⊕ Empty) := φ.relabel Sum.inl
  have hφ' : ∀ {X : Type} [K.Structure X] (x : X) (v : Empty → X),
      φ'.Realize (Sum.elim (fun _ => x) v) ↔ φ.Realize fun _ => x := fun x v => by
    rw [Formula.realize_relabel, Sum.elim_comp_inl]
  refine I.toTransfiniteSpec.isUnion_limit.mem_range_of_realize φ' i₀ Empty.elim
    (fun j hj z hz => ?_) z ((hφ' _ _).2 hz)
  refine I.toTransfiniteSpec.build_isContinuous.mem_range_of_realize φ' i₀ Empty.elim
    (fun p j hpj hp _ z hz => ?_) j hj z hz
  have hinv := vaughtSpec_inv HM HN p
  obtain ⟨w, rfl⟩ := (I.buildSuccEquiv hpj hinv).toEquiv.surjective z
  have hw : φ.Realize fun _ => w :=
    ((I.buildSuccEquiv hpj hinv).toElementaryEmbedding.map_formula φ fun _ => w).1
      ((hφ' _ _).1 hz)
  refine ⟨(hinv.equiv HM).symm ⟨w, hφU w hw⟩, ?_⟩
  rw [← I.buildSuccEquiv_step hpj hinv]
  exact congrArg (I.buildSuccEquiv hpj hinv)
    (congrArg Subtype.val ((hinv.equiv HM).apply_symm_apply _))

end Vaught

section Vaught

variable {K : Language.{0, 0}}

/-- **Vaught's two-cardinal theorem**, the construction (Ramsey, REU 2010, proof of Theorem 4.9;
Marker, §4.3): for a countable language `K`, if a model `P₀` of the theory of Vaughtian pairs for
$\varphi(x)$ satisfies the translation of a `K`-theory `T` into the language of pairs, then `T`
has a model of cardinality $\aleph_1$ in which `φ` has exactly $\aleph_0$ solutions. -/
theorem exists_card_eq_aleph_one_of_vaughtianPairTheory (hK : K.card ≤ ℵ₀) {φ : K.Formula Unit}
    (T : K.Theory) (P₀ : Type) [K.withPred.Structure P₀]
    [h₀ : P₀ ⊨ K.vaughtianPairTheory φ ∪ K.lhomWithPred.onTheory T] :
    ∃ (Q : Type) (_ : K.Structure Q), Q ⊨ T ∧ #Q = ℵ₁ ∧
      #{x : Q | φ.Realize fun _ => x} = ℵ₀ := by
  have : P₀ ⊨ pairTheory K :=
    Theory.Model.mono h₀ (Set.subset_union_left.trans (Set.subset_union_left.trans
      Set.subset_union_left))
  have : Nonempty P₀ := by
    obtain ⟨x, -⟩ := realize_notAllPredSentence.1 (Theory.realize_sentence_of_mem
      (K.vaughtianPairTheory φ ∪ K.lhomWithPred.onTheory T)
      (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_insert _ _)))) :
      P₀ ⊨ notAllPredSentence K)
    exact ⟨x⟩
  obtain ⟨N, _, _, _, _, hNc, hNeq, hNhom, hMhom, htypes⟩ :=
    exists_countable_homogeneous_pair hK P₀
  have hN : N ⊨ K.vaughtianPairTheory φ ∪ K.lhomWithPred.onTheory T := hNeq.symm.theory_model
  rw [Theory.model_union_iff, model_vaughtianPairTheory_iff, LHom.onTheory_model] at hN
  obtain ⟨⟨-, hx₀, hφU, hinf⟩, hNT⟩ := hN
  let M := predElementarySubstructure K N
  have := hinf.to_subtype
  have hMinf : {x : M | φ.Realize fun _ => x}.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun x : {x : N | x ∈ predSet K N ∧
      φ.Realize fun _ => x} => (⟨x.1, x.2.1⟩ : M)) (fun x y h => Subtype.ext
        (congrArg (fun z : M => (z : N)) h)) fun x => ?_
    exact ((predEmbedding K N).map_formula φ fun _ => (⟨x.1, x.2.1⟩ : M)).1 x.2.2
  have HM : VaughtInv K M M := ⟨inferInstance, ⟨⟨_, (Classical.arbitrary
    {x : N | x ∈ predSet K N ∧ φ.Realize fun _ => x}).2.1⟩⟩, hMhom, fun _ => rfl⟩
  have HN : VaughtInv K M N := ⟨hNc, ⟨hx₀.choose⟩, hNhom, htypes⟩
  let I := vaughtSpec (K := K) (N := N) HM HN
  obtain ⟨i₀, -, hi₀⟩ :=
    (wellFounded_lt (α := (Ordinal.omega.{0} 1).ToType)).has_min Set.univ Set.univ_nonempty
  have hmin : IsMin i₀ := fun j _ => not_lt.1 (hi₀ j (Set.mem_univ j))
  let e : M ↪ₑ[K] I.toTransfiniteSpec.limit :=
    (I.toTransfiniteSpec.toLimit i₀).comp
      (I.toTransfiniteSpec.buildStartEquiv hmin).toElementaryEmbedding
  refine ⟨I.toTransfiniteSpec.limit, inferInstance,
    e.elementarilyEquivalent.theory_model_iff.1
      ((predEmbedding K N).elementarilyEquivalent.theory_model_iff.2 hNT),
    le_antisymm I.toTransfiniteSpec.card_limit_le ?_, le_antisymm ?_ ?_⟩
  · -- the chain is proper at every successor step
    have := I.toTransfiniteSpec.isUnion_limit.lift_card_index_le
      (vaughtSpec_not_surjective HM HN hx₀)
    rwa [lift_id, lift_id, mk_toType, Ordinal.card_omega] at this
  · -- the solutions of `φ` all lie in the first stage, which is countable
    have := (vaughtSpec_inv HM HN i₀).1
    exact (Cardinal.mk_le_mk_of_subset fun z hz => vaughtSpec_mem_range HM HN hφU i₀ z hz).trans
      (mk_le_aleph0_iff.2 (Set.countable_range _).to_subtype)
  · -- the solutions of `φ` in `M` are infinitely many
    have := (hMinf.image e.injective.injOn).to_subtype
    refine (Cardinal.aleph0_le_mk (e '' {x : M | φ.Realize fun _ => x})).trans
      (Cardinal.mk_le_mk_of_subset ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact (e.map_formula φ _).2 hx

end Vaught

/-! ### Naming the parameters -/

section Constants

variable {L : Language.{u, v}} {γ : Type*}

/-- An elementary embedding `j`, with the new constants interpreted by `a` in the domain and by
$j \circ a$ in the codomain, is elementary for the language with the constants. -/
def ElementaryEmbedding.withParamConstants {M N : Type*} [L.Structure M] [L.Structure N]
    (j : M ↪ₑ[L] N) (a : γ → M) :
    letI := constantsOn.structure a
    letI := constantsOn.structure (j ∘ a)
    M ↪ₑ[L[[γ]]] N :=
  letI := constantsOn.structure a
  letI := constantsOn.structure (j ∘ a)
  { toFun := j
    map_formula' := fun k ψ x => by
      rw [Formula.Realize, Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv,
        ← BoundedFormula.realize_constantsVarsEquiv]
      have e : Sum.elim (fun c => ((L.con c : L[[γ]].Constants) : N)) (j ∘ x) =
          j ∘ Sum.elim (fun c => ((L.con c : L[[γ]].Constants) : M)) x := by
        ext (_ | _) <;> rfl
      rw [e, show (default : Fin 0 → N) = j ∘ default from Subsingleton.elim _ _,
        j.map_boundedFormula] }

/-- The underlying map of `j.withParamConstants a` is `j`. -/
@[simp]
theorem ElementaryEmbedding.coe_withParamConstants {M N : Type*} [L.Structure M]
    [L.Structure N] (j : M ↪ₑ[L] N) (a : γ → M) : ⇑(j.withParamConstants a) = j :=
  rfl

end Constants

/-! ### Vaught's two-cardinal theorem -/

namespace Theory

variable {L : Language.{0, 0}} {T : L.Theory}

/-- **Vaught's two-cardinal theorem, from a Vaughtian pair** (Ramsey, REU 2010, proof of
Theorem 4.9; Marker, §4.3): for a theory `T` in a countable language, a Vaughtian pair gives an
$(\aleph_1, \aleph_0)$-model: a model of cardinality $\aleph_1$ with a definable set of
cardinality $\aleph_0$. -/
theorem hasTwoCardinalModel_of_hasVaughtianPair (hL : L.card ≤ ℵ₀) (h : T.HasVaughtianPair) :
    T.HasTwoCardinalModel (Cardinal.aleph 1) ℵ₀ := by
  obtain ⟨M, N, _, _, _, hNT, j, n, φ, a, hj, hinf, hsub⟩ := h
  let K := L[[Fin n]]
  let _ := constantsOn.structure a
  let _ := constantsOn.structure (j ∘ a)
  let j' : M ↪ₑ[K] N := j.withParamConstants a
  let _ := predStructure (Set.range j')
  have hpair : N ⊨ pairTheory K := model_pairTheory_pair j'
  have hK : K.card ≤ ℵ₀ := by
    rw [card_withConstants, Cardinal.lift_id, Cardinal.mk_fin, Cardinal.lift_natCast]
    exact Cardinal.add_le_aleph0.2 ⟨hL, (Cardinal.natCast_lt_aleph0).le⟩
  have hφ : ∀ x : N, (paramFormula φ id).Realize (fun _ => x) ↔ x ∈ defSet φ (j ∘ a) :=
    fun x => realize_paramFormula' φ id _
  have hvp : N ⊨ K.vaughtianPairTheory (paramFormula φ id) := by
    rw [model_vaughtianPairTheory_iff]
    refine ⟨hpair, ?_, fun x hx => hsub ((hφ x).1 hx), ?_⟩
    · obtain ⟨x, hx⟩ := not_forall.1 hj
      exact ⟨x, fun ⟨y, hy⟩ => hx ⟨y, hy⟩⟩
    · refine (hinf.image j.injective.injOn).mono ?_
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, (hφ _).2 ((mem_defSet_comp_iff j).2 hx)⟩
  have hT' : N ⊨ K.lhomWithPred.onTheory ((L.lhomWithConstants (Fin n)).onTheory T) := by
    rw [LHom.onTheory_model, LHom.onTheory_model]
    exact hNT
  have : N ⊨ K.vaughtianPairTheory (paramFormula φ id) ∪
      K.lhomWithPred.onTheory ((L.lhomWithConstants (Fin n)).onTheory T) :=
    Theory.model_union_iff.2 ⟨hvp, hT'⟩
  obtain ⟨Q, _, hQT, hQ, hQφ⟩ := exists_card_eq_aleph_one_of_vaughtianPairTheory hK
    (φ := paramFormula φ id) ((L.lhomWithConstants (Fin n)).onTheory T) N
  let _ : L.Structure Q := (L.lhomWithConstants (Fin n)).reduct Q
  refine ⟨Q, inferInstance, (LHom.onTheory_model _ T).1 hQT, n, φ,
    fun i => ((L.con i : K.Constants) : Q), hQ, ?_⟩
  rw [← hQφ]
  congr 2
  ext x
  exact (realize_paramFormula' φ id _).symm

/-- **Ramsey, Lemma 4.3**: for a theory in a countable language, a $(\kappa, \lambda)$-model with
$\kappa > \lambda \ge \aleph_0$ gives a Vaughtian pair. -/
theorem HasTwoCardinalModel.hasVaughtianPair (hL : L.card ≤ ℵ₀) {κ μ : Cardinal.{0}}
    (h : T.HasTwoCardinalModel κ μ) (hμ : ℵ₀ ≤ μ) (hμκ : μ < κ) : T.HasVaughtianPair := by
  obtain ⟨M, _, _, n, φ, a, hM, hφ⟩ := h
  obtain ⟨S, hsS, hS⟩ := exists_elementarySubstructure_card_le_of_subset
    (defSet φ a ∪ range a) hμ ((mk_union_le _ _).trans ((add_le_add hφ.le
      ((countable_range a).le_aleph0.trans hμ)).trans (add_eq_self hμ).le)) (hL.trans hμ)
  have hinf : (defSet φ a).Infinite := Set.infinite_coe_iff.1 (Cardinal.infinite_iff.2 (hφ ▸ hμ))
  let a' : Fin n → S := fun i => ⟨a i, hsS (Or.inr ⟨i, rfl⟩)⟩
  refine ⟨S, M, inferInstance, inferInstance, inferInstance, inferInstance, S.subtype, n, φ, a',
    fun hs => ?_, fun hfin => hinf ?_, fun z hz => ⟨⟨z, hsS (Or.inl hz)⟩, rfl⟩⟩
  · exact (hM ▸ (mk_le_of_surjective hs).trans hS).not_gt hμκ
  · refine (hfin.image S.subtype).subset fun x hx => ⟨⟨x, hsS (Or.inl hx)⟩, ?_, rfl⟩
    exact (mem_defSet_comp_iff S.subtype (φ := φ) (a := a')).1 hx

/-- **Vaught's two-cardinal theorem** (Ramsey, REU 2010, Theorem 4.9; Marker, §4.3): for a
theory in a countable language, a $(\kappa, \lambda)$-model with $\kappa > \lambda \ge \aleph_0$
gives an $(\aleph_1, \aleph_0)$-model. -/
theorem HasTwoCardinalModel.hasTwoCardinalModel_aleph_one (hL : L.card ≤ ℵ₀)
    {κ μ : Cardinal.{0}} (h : T.HasTwoCardinalModel κ μ) (hμ : ℵ₀ ≤ μ) (hμκ : μ < κ) :
    T.HasTwoCardinalModel (Cardinal.aleph 1) ℵ₀ :=
  hasTwoCardinalModel_of_hasVaughtianPair hL (h.hasVaughtianPair hL hμ hμκ)

/-- **Countable Vaughtian pairs** (Ramsey, REU 2010, Lemma 4.5; Marker, §4.3): for a
theory in a countable language, a Vaughtian pair gives a Vaughtian pair of countable models. -/
theorem exists_countable_vaughtianPair (hL : L.card ≤ ℵ₀) (h : T.HasVaughtianPair) :
    ∃ (M N : Type) (_ : L.Structure M) (_ : L.Structure N) (_ : M ⊨ T) (_ : N ⊨ T)
      (j : M ↪ₑ[L] N) (n : ℕ) (φ : L.Formula (Unit ⊕ Fin n)) (a : Fin n → M),
      Countable N ∧ ¬ Function.Surjective j ∧ (defSet φ a).Infinite ∧
        defSet φ (j ∘ a) ⊆ Set.range j := by
  obtain ⟨M, N, _, _, _, hNT, j, n, φ, a, hj, hinf, hsub⟩ := h
  let _ := predStructure (Set.range j)
  have : N ⊨ pairTheory L := model_pairTheory_pair j
  obtain ⟨S, hS, hSc⟩ := exists_elementarySubstructure_card_le_of_subset (L := L.withPred)
    (Set.range (j ∘ a)) le_rfl (countable_range _).le_aleph0 (card_withPred_le_aleph0 hL)
  let _ : L.Structure S := L.lhomWithPred.reduct S
  let E : S ↪ₑ[L] N := S.subtype.withPredReduct
  let b : Fin n → S := fun i => ⟨j (a i), hS ⟨i, rfl⟩⟩
  have hreal : ∀ ψ : L.withPred.Formula (Fin n), ψ.Realize b ↔ ψ.Realize (j ∘ a) :=
    fun ψ => (S.subtype.map_formula ψ b).symm
  let J := predEmbedding L S
  have hbU : ∀ i, b i ∈ predSet L S := fun i => (map_mem_predSet_iff S.subtype).1 ⟨a i, rfl⟩
  let a₀ : Fin n → predElementarySubstructure L S := fun i => ⟨b i, hbU i⟩
  have hST : S ⊨ T := (E.elementarilyEquivalent.theory_model_iff).2 hNT
  refine ⟨predElementarySubstructure L S, S, inferInstance, inferInstance,
    (J.elementarilyEquivalent.theory_model_iff).2 hST, hST, J, n, φ, a₀,
    mk_le_aleph0_iff.1 hSc, ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := not_forall.1 hj
    have hN : N ⊨ notAllPredSentence L :=
      realize_notAllPredSentence.2 ⟨x, fun ⟨y, hy⟩ => hx ⟨y, hy⟩⟩
    obtain ⟨z, hz⟩ := realize_notAllPredSentence.1 ((S.realize_sentence _).2 hN)
    intro hs
    obtain ⟨y, rfl⟩ := hs z
    exact hz y.2
  · have hN : ∀ k, (atLeastInPredFormula φ k).Realize (j ∘ a) :=
      (forall_realize_atLeastInPredFormula_iff φ (j ∘ a)).2
        ((hinf.image j.injective.injOn).mono (by
          rintro _ ⟨x, hx, rfl⟩
          exact ⟨⟨x, rfl⟩, (mem_defSet_comp_iff j).2 hx⟩))
    have hSinf := (forall_realize_atLeastInPredFormula_iff φ b).1 fun k => (hreal _).2 (hN k)
    have := hSinf.to_subtype
    refine Set.infinite_of_injective_forall_mem
      (f := fun x : {x : S | x ∈ predSet L S ∧ φ.Realize (Sum.elim (fun _ => x) b)} =>
        (⟨x.1, x.2.1⟩ : predElementarySubstructure L S))
      (fun x y hxy => Subtype.ext (congrArg (fun z : predElementarySubstructure L S => (z : S))
        hxy)) fun x => ?_
    rw [mem_defSet, ← J.map_formula]
    convert x.2.2 using 2
    ext (_ | _) <;> rfl
  · have hb : (subsetPredFormula φ).Realize b :=
      (hreal _).2 ((realize_subsetPredFormula φ _).2 fun x hx => hsub hx)
    intro z hz
    exact ⟨⟨z, (realize_subsetPredFormula φ b).1 hb z hz⟩, rfl⟩

end Theory

end Language

end FirstOrder
