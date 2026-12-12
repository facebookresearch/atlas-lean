/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Basic
public import CSLibExt.Logics.FirstOrder.Symbols
public import Mathlib.Data.Set.Card
public import Mathlib.ModelTheory.Satisfiability
public import MathlibExt.ModelTheory.PrenexReduction

/-!
# Prefix-vocabulary classes

A class restricts the quantifier prefix, the number of distinct symbols actually used at each
arity, and the use of equality. Prefix blocks have the ordinary regular-expression interpretation,
and symbol bounds apply separately at each arity. Vocabulary counts reuse Atlas's first-order
symbol sets. The satisfiability problem uses a structural coding over a fixed countable vocabulary.
No classification of decidable and undecidable classes is asserted here.

## References

* E. Börger, E. Grädel, and Y. Gurevich, *The Classical Decision Problem*, Springer, 1997,
  p. 6 (prefix expressions) and Definition 1.3.1, p. 8 (prefix-vocabulary classes),
  doi:10.1007/978-3-642-59207-2.
* Yu. Sh. Gurevich, *The decision problem for standard classes*, Journal of Symbolic Logic
  41 (1976), 460–464, uses a different prefix and vocabulary convention for its classification.
-/

@[expose] public section

namespace FirstOrder.Language

/-- One occurrence, or any finite number of occurrences, of a quantifier. -/
inductive PrefixBlock
  | one (q : PrenexQuantifier)
  | anyNumber (q : PrenexQuantifier)

/-- The prefix is a concatenation of the specified blocks. A repeated block can be empty. -/
def PrefixBlock.Matches : List PrefixBlock → List PrenexQuantifier → Prop
  | [], qs => qs = []
  | .one q :: bs, qs => ∃ tail, qs = q :: tail ∧ Matches bs tail
  | .anyNumber q :: bs, qs =>
      ∃ (n : ℕ) (tail : List PrenexQuantifier), qs = List.replicate n q ++ tail ∧ Matches bs tail

/-- The outer sequence of quantifiers, in order from the outside towards the matrix. -/
def PrenexFormula.outerPrefix {L : Language} {α : Type*} :
    ∀ {n}, PrenexFormula L α n → List PrenexQuantifier
  | _, .quant q φ => q :: φ.outerPrefix
  | _, _ => []

/-- The surface formula contains an equality atom. The logical equality sign is not an element
of `L.Symbols`, so it is checked separately from `Cslib.Logic.FOL.formulaSymbols`. -/
def PrenexFormula.UsesEquality {L : Language} {α : Type*} :
    ∀ {n}, PrenexFormula L α n → Prop
  | _, .equal _ _ => True
  | _, .bot | _, .rel _ _ => False
  | _, .neg φ | _, .quant _ φ => φ.UsesEquality
  | _, .conj φ ψ | _, .disj φ ψ | _, .imp φ ψ | _, .iff φ ψ => φ.UsesEquality ∨ ψ.UsesEquality

/-- The constraints defining a prefix-vocabulary class. `none` allows every prefix, `⊤` places
no bound at the given arity, and `0` excludes symbols of that arity. The usual positive-arity
lists specify entries at `1, 2, …`; set the entry at `0` to `0` if nullary symbols are excluded. -/
structure PrefixVocabularyClass where
  prefixBlocks : Option (List PrefixBlock)
  relationBound : ℕ → ℕ∞
  functionBound : ℕ → ℕ∞
  allowsEquality : Bool

/-- The quantifier prefix is allowed by the class's block pattern. -/
def PrefixVocabularyClass.AllowsPrefix (C : PrefixVocabularyClass) (qs : List PrenexQuantifier) :
    Prop :=
  match C.prefixBlocks with
  | none => True
  | some bs => PrefixBlock.Matches bs qs

/-- A member is a closed prenex formula with an allowed prefix and vocabulary. The bounds count
distinct symbols used by the formula, not all symbols available in the ambient language. -/
def PrefixVocabularyClass.Contains (C : PrefixVocabularyClass) {L : Language}
    (φ : PrenexFormula L Empty 0) : Prop :=
  let S := Cslib.Logic.FOL.formulaSymbols φ.toBoundedFormula
  φ.IsPrenex ∧ C.AllowsPrefix φ.outerPrefix ∧
    (φ.UsesEquality → C.allowsEquality = true) ∧
    (∀ n, {r : Σ k, L.Relations k | Sum.inr r ∈ S ∧ r.1 = n}.encard ≤ C.relationBound n) ∧
    (∀ n, {f : Σ k, L.Functions k | Sum.inl f ∈ S ∧ f.1 = n}.encard ≤ C.functionBound n)

/-- The standard countable vocabulary, with natural-numbered symbols at each arity. -/
def prefixVocabularyLanguage : Language where
  Functions := fun _ => ℕ
  Relations := fun _ => ℕ

/-- A structural term code in the standard prefix-vocabulary language: a variable carries its
bound index, and an application carries its arity, symbol index, and argument codes. -/
def Term.prefixVocabularyCode {n : ℕ} :
    prefixVocabularyLanguage.Term (Empty ⊕ Fin n) → ℕ
  | .var (.inl v) => nomatch v
  | .var (.inr i) => Nat.pair 0 i.val
  | .func (l := k) f ts =>
      Nat.pair 1 (Nat.pair k (Nat.pair f (Encodable.encode (List.ofFn fun i =>
        (ts i).prefixVocabularyCode))))

/-- A structural Gödel code for the surface syntax over `prefixVocabularyLanguage`.
Each node has a distinct constructor tag, and symbol entries include both arity and index.
Tuples of immediate subterm codes are encoded as lists of natural numbers. -/
def PrenexFormula.prefixVocabularyCode :
    ∀ {n}, PrenexFormula prefixVocabularyLanguage Empty n → ℕ
  | _, .bot => Nat.pair 0 0
  | _, .equal s t => Nat.pair 1 (Nat.pair s.prefixVocabularyCode t.prefixVocabularyCode)
  | _, .rel (k := k) r ts =>
      Nat.pair 2 (Nat.pair k (Nat.pair r (Encodable.encode (List.ofFn fun i =>
        (ts i).prefixVocabularyCode))))
  | _, .neg φ => Nat.pair 3 φ.prefixVocabularyCode
  | _, .conj φ ψ => Nat.pair 4 (Nat.pair φ.prefixVocabularyCode ψ.prefixVocabularyCode)
  | _, .disj φ ψ => Nat.pair 5 (Nat.pair φ.prefixVocabularyCode ψ.prefixVocabularyCode)
  | _, .imp φ ψ => Nat.pair 6 (Nat.pair φ.prefixVocabularyCode ψ.prefixVocabularyCode)
  | _, .iff φ ψ => Nat.pair 7 (Nat.pair φ.prefixVocabularyCode ψ.prefixVocabularyCode)
  | _, .quant q φ =>
      Nat.pair 8 (Nat.pair (match q with | .all => 0 | .ex => 1) φ.prefixVocabularyCode)

private theorem encodedTuple_eq_iff {k : ℕ} {f g : Fin k → ℕ} :
    Encodable.encode (List.ofFn f) = Encodable.encode (List.ofFn g) ↔ f = g :=
  Encodable.encode_injective.eq_iff.trans List.ofFn_inj

/-- Term codes distinguish terms in a fixed bound-variable context. -/
theorem Term.prefixVocabularyCode_injective {n : ℕ} : Function.Injective
    (Term.prefixVocabularyCode (n := n)) := by
  intro s
  induction s with
  | var i =>
      obtain (v | i) := i
      · exact v.elim
      · intro t h
        cases t with
        | var j =>
            obtain (v | j) := j
            · exact v.elim
            · have hij : i.val = j.val := (Nat.pair_eq_pair.mp h).2
              rw [Fin.ext hij]
        | func => simp [Term.prefixVocabularyCode] at h
  | @func k f ts ih =>
      intro t h
      cases t with
      | var j =>
          obtain (v | j) := j
          · exact v.elim
          · simp [Term.prefixVocabularyCode] at h
      | @func l g us =>
          simp only [Term.prefixVocabularyCode, Nat.pair_eq_pair, true_and] at h
          obtain ⟨ha, hrest⟩ := h
          subst l
          have hf : f = g := (Nat.pair_eq_pair.mp hrest).1
          have htu := encodedTuple_eq_iff.mp (Nat.pair_eq_pair.mp hrest).2
          have ht : ts = us := funext fun i => ih i (congrFun htu i)
          exact congrArg₂ (Term.func (l := k)) hf ht

/-- Formula codes distinguish surface formulas, including the kind of each quantifier. -/
theorem PrenexFormula.prefixVocabularyCode_injective {n : ℕ} : Function.Injective
    (PrenexFormula.prefixVocabularyCode (n := n)) := by
  intro φ
  induction φ <;> intro ψ h <;> cases ψ <;>
    simp only [PrenexFormula.prefixVocabularyCode, Nat.pair_eq_pair, Nat.reduceEqDiff,
      true_and, false_and] at h
  case bot.bot => rfl
  case equal.equal s t s' t' =>
    exact congrArg₂ PrenexFormula.equal
      (Term.prefixVocabularyCode_injective h.1) (Term.prefixVocabularyCode_injective h.2)
  case rel.rel k r ts l s us =>
    obtain ⟨ha, hrest⟩ := h
    subst l
    have hs : r = s := (Nat.pair_eq_pair.mp hrest).1
    have htu := encodedTuple_eq_iff.mp (Nat.pair_eq_pair.mp hrest).2
    have ht : ts = us := funext fun i => Term.prefixVocabularyCode_injective (congrFun htu i)
    exact congrArg₂ (PrenexFormula.rel (k := k)) hs ht
  case neg.neg _ ih _ => exact congrArg PrenexFormula.neg (ih h)
  case conj.conj _ _ ih₁ ih₂ _ _ => exact congrArg₂ PrenexFormula.conj (ih₁ h.1) (ih₂ h.2)
  case disj.disj _ _ ih₁ ih₂ _ _ => exact congrArg₂ PrenexFormula.disj (ih₁ h.1) (ih₂ h.2)
  case imp.imp _ _ ih₁ ih₂ _ _ => exact congrArg₂ PrenexFormula.imp (ih₁ h.1) (ih₂ h.2)
  case iff.iff _ _ ih₁ ih₂ _ _ => exact congrArg₂ PrenexFormula.iff (ih₁ h.1) (ih₂ h.2)
  case quant.quant q _ ih r _ =>
    have hqr : q = r := by cases q <;> cases r <;> simp_all
    subst r
    exact congrArg (PrenexFormula.quant q) (ih h.2)

/-- A class has decidable satisfiability if a multi-stack machine decides the satisfiability
of its members over `prefixVocabularyLanguage`, on their structural Gödel codes.
Answers on other natural numbers are unrestricted. No caller-chosen coding is involved. -/
def PrefixVocabularyClass.HasDecidableSatisfiability (C : PrefixVocabularyClass) : Prop :=
  ∃ accepts : ℕ → Prop,
    Cslib.Decidability.TM2Decidable accepts ∧
    ∀ φ : PrenexFormula prefixVocabularyLanguage Empty 0, C.Contains φ →
      (accepts φ.prefixVocabularyCode ↔
        ({φ.toBoundedFormula} : prefixVocabularyLanguage.Theory).IsSatisfiable)

end FirstOrder.Language
