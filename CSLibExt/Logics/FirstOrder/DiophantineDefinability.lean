/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.Arithmetic
public import CSLibExt.Logics.FirstOrder.GodelNumbering
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.NumberTheory.Dioph

/-!
# Diophantine sets are arithmetically definable

Every Diophantine set `S` of natural numbers is defined in the standard model `ℕ` by an
arithmetic formula `φ(x)` of the form `∃ y⃗, t₁(x, y⃗) = t₂(x, y⃗)`, and every model of the four
recursion axioms of Robinson's Q for addition and multiplication satisfies `φ(n̄)` for each
`n ∈ S`: there the numerals add and multiply as the numbers they name, so a witness in `ℕ` gives
the witness of numerals.

For a sentence code, `existsEq φ m` is the sentence `∃ x, x = m ∧ φ(x)`, and its Gödel number
`existsCode (codeFormula φ) m` is a primitive recursive function of the code of `φ` and of `m`;
this replaces substitution of a numeral in diagonal arguments. The Gödel numbering
`Cslib.Logic.ChurchWanted.codeSentence` is injective.

## References

- M. Davis, *Hilbert's tenth problem is unsolvable*, The American Mathematical Monthly 80 (1973),
  233-269 (Diophantine definitions of recursively enumerable sets).
-/

@[expose] public section

/-! ### Injectivity of the Gödel numbering -/

namespace Cslib.Logic.ChurchWanted

open FirstOrder FirstOrder.Language Cslib.Logic.FOL

private theorem pair_ne_zero_of_left {a b : ℕ} (h : a ≠ 0) : Nat.pair a b ≠ 0 := by
  intro h0
  have := congrArg Nat.unpair h0
  rw [Nat.unpair_pair] at this
  exact h (congrArg Prod.fst this)

/-- The numbering of tuples of a fixed length is injective. -/
theorem codeTuple_injective : ∀ {l : ℕ}, Function.Injective (codeTuple (l := l))
  | 0 => fun _ _ _ => funext fun i => i.elim0
  | l + 1 => fun xs ys h => by
    simp only [codeTuple, Nat.pair_eq_pair] at h
    have h1 := codeTuple_injective h.1
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact h.2
    · exact congrFun h1 j

/-- The numbering of terms with `n` bound variables is injective. -/
theorem codeTerm_injective {n : ℕ} : Function.Injective (codeTerm (n := n)) := by
  intro s
  induction s with
  | var a =>
    intro t h
    rcases a with e | i
    · exact e.elim
    cases t with
    | var b =>
      rcases b with e | j
      · exact e.elim
      simp only [codeTerm, Nat.pair_eq_pair, true_and] at h
      rw [Fin.ext h]
    | func g us =>
      simp only [codeTerm, Nat.pair_eq_pair] at h
      omega
  | func f ts ih =>
    intro t h
    cases t with
    | var b =>
      rcases b with e | j
      · exact e.elim
      simp only [codeTerm, Nat.pair_eq_pair] at h
      omega
    | func g us =>
      simp only [codeTerm, Nat.pair_eq_pair, true_and] at h
      obtain ⟨hf, ht⟩ := h
      cases f <;> cases g <;> simp only [codeFun] at hf <;> (try omega) <;>
      · have := codeTuple_injective ht
        congr
        funext i
        exact ih i (congrFun this i)

/-- The numbering of formulas with `n` bound variables is injective. -/
theorem codeFormula_injective : ∀ {n : ℕ},
    Function.Injective (codeFormula (n := n)) := by
  intro n φ
  induction φ with
  | falsum =>
    intro ψ h
    cases ψ with
    | falsum => rfl
    | equal => exact absurd h.symm (pair_ne_zero_of_left (by omega))
    | rel R _ => exact R.elim
    | imp => exact absurd h.symm (pair_ne_zero_of_left (by omega))
    | all => exact absurd h.symm (pair_ne_zero_of_left (by omega))
  | equal t₁ t₂ =>
    intro ψ h
    cases ψ with
    | falsum => exact absurd h (pair_ne_zero_of_left (by omega))
    | equal s₁ s₂ =>
      simp only [codeFormula, Nat.pair_eq_pair, true_and] at h
      rw [codeTerm_injective h.1, codeTerm_injective h.2]
    | rel R _ => exact R.elim
    | imp => simp only [codeFormula, Nat.pair_eq_pair] at h; omega
    | all => simp only [codeFormula, Nat.pair_eq_pair] at h; omega
  | rel R _ => exact R.elim
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro ψ h
    cases ψ with
    | falsum => exact absurd h (pair_ne_zero_of_left (by omega))
    | equal => simp only [codeFormula, Nat.pair_eq_pair] at h; omega
    | rel R _ => exact R.elim
    | imp ψ₁ ψ₂ =>
      simp only [codeFormula, Nat.pair_eq_pair, true_and] at h
      rw [ih₁ h.1, ih₂ h.2]
    | all => simp only [codeFormula, Nat.pair_eq_pair] at h; omega
  | all φ ih =>
    intro ψ h
    cases ψ with
    | falsum => exact absurd h (pair_ne_zero_of_left (by omega))
    | equal => simp only [codeFormula, Nat.pair_eq_pair] at h; omega
    | rel R _ => exact R.elim
    | imp => simp only [codeFormula, Nat.pair_eq_pair] at h; omega
    | all ψ =>
      simp only [codeFormula, Nat.pair_eq_pair, true_and] at h
      rw [ih h]

/-- The Gödel numbering of arithmetic sentences is injective. -/
theorem codeSentence_injective : Function.Injective codeSentence :=
  codeFormula_injective

end Cslib.Logic.ChurchWanted

namespace Cslib.Logic.FOL.Arithmetic

open FirstOrder FirstOrder.Language

/-! ### Terms with free variables -/

section Terms

variable {α : Type}

/-- The successor of a term with free variables of any type. -/
def succT (t : ArithmeticLanguage.Term α) : ArithmeticLanguage.Term α :=
  Term.func .succ ![t]

/-- The sum of two terms with free variables of any type. -/
def addT (s t : ArithmeticLanguage.Term α) : ArithmeticLanguage.Term α :=
  Term.func .add ![s, t]

/-- The product of two terms with free variables of any type. -/
def mulT (s t : ArithmeticLanguage.Term α) : ArithmeticLanguage.Term α :=
  Term.func .mul ![s, t]

/-- The numeral for `n`, with free variables of any type. -/
def numT : ℕ → ArithmeticLanguage.Term α
  | 0 => zeroTerm
  | n + 1 => succT (numT n)

@[simp] theorem realize_zeroTerm (v : α → ℕ) :
    (zeroTerm : ArithmeticLanguage.Term α).realize v = 0 := rfl

@[simp] theorem realize_succT (t : ArithmeticLanguage.Term α) (v : α → ℕ) :
    (succT t).realize v = t.realize v + 1 := rfl

@[simp] theorem realize_addT (s t : ArithmeticLanguage.Term α) (v : α → ℕ) :
    (addT s t).realize v = s.realize v + t.realize v := rfl

@[simp] theorem realize_mulT (s t : ArithmeticLanguage.Term α) (v : α → ℕ) :
    (mulT s t).realize v = s.realize v * t.realize v := rfl

@[simp] theorem realize_numT (n : ℕ) (v : α → ℕ) :
    (numT n : ArithmeticLanguage.Term α).realize v = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [numT, ih]

end Terms

/-! ### Numerals in models of the recursion axioms of Q -/

section Numerals

variable {M : Type} [ArithmeticLanguage.Structure M]

private theorem realize_func0 {α : Type*} (f : ArithmeticLanguage.Functions 0)
    (ts : Fin 0 → ArithmeticLanguage.Term α) (v : α → M) :
    (Term.func f ts).realize v = Structure.funMap f ![] := by
  simp only [Term.realize]
  congr 1
  funext i
  exact i.elim0

private theorem realize_func1 {α : Type*} (f : ArithmeticLanguage.Functions 1)
    (t : ArithmeticLanguage.Term α) (v : α → M) :
    (Term.func f ![t]).realize v = Structure.funMap f ![t.realize v] := by
  simp only [Term.realize]
  congr 1
  funext i
  fin_cases i
  rfl

private theorem realize_func2 {α : Type*} (f : ArithmeticLanguage.Functions 2)
    (s t : ArithmeticLanguage.Term α) (v : α → M) :
    (Term.func f ![s, t]).realize v = Structure.funMap f ![s.realize v, t.realize v] := by
  simp only [Term.realize]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem realize_zero' {α : Type*} (ts : Fin 0 → ArithmeticLanguage.Term α) (v : α → M) :
    (Term.func ArithmeticFunctions.zero ts : ArithmeticLanguage.Term α).realize v =
      Structure.funMap (L := ArithmeticLanguage) ArithmeticFunctions.zero ![] :=
  realize_func0 _ _ _

private theorem realize_succ' {α : Type*} (t : ArithmeticLanguage.Term α) (v : α → M) :
    (Term.func ArithmeticFunctions.succ ![t] : ArithmeticLanguage.Term α).realize v =
      Structure.funMap (L := ArithmeticLanguage) ArithmeticFunctions.succ ![t.realize v] :=
  realize_func1 _ _ _

private theorem realize_add' {α : Type*} (s t : ArithmeticLanguage.Term α) (v : α → M) :
    (Term.func ArithmeticFunctions.add ![s, t] : ArithmeticLanguage.Term α).realize v =
      Structure.funMap (L := ArithmeticLanguage) ArithmeticFunctions.add
        ![s.realize v, t.realize v] :=
  realize_func2 _ _ _ _

private theorem realize_mul' {α : Type*} (s t : ArithmeticLanguage.Term α) (v : α → M) :
    (Term.func ArithmeticFunctions.mul ![s, t] : ArithmeticLanguage.Term α).realize v =
      Structure.funMap (L := ArithmeticLanguage) ArithmeticFunctions.mul
        ![s.realize v, t.realize v] :=
  realize_func2 _ _ _ _

/-- The value in `M` of the numeral for `n`. -/
private def num (M : Type) [ArithmeticLanguage.Structure M] (n : ℕ) : M :=
  (numeral n).realize (default : Empty → M)

private theorem num_zero :
    num M 0 = Structure.funMap (L := ArithmeticLanguage) ArithmeticFunctions.zero ![] :=
  realize_func0 _ _ _

private theorem num_succ (n : ℕ) :
    num M (n + 1) =
      Structure.funMap (L := ArithmeticLanguage) ArithmeticFunctions.succ ![num M n] :=
  realize_func1 _ _ _

private theorem q3 (h : M ⊨ qAxiomThree) (x : M) :
    Structure.funMap (L := ArithmeticLanguage) ArithmeticFunctions.add
      ![x, Structure.funMap (L := ArithmeticLanguage) ArithmeticFunctions.zero ![] ] = x := by
  have h' := BoundedFormula.realize_all.mp h x
  simpa [qAxiomThree, eqF, tAdd, bvar, zeroTermBound, BoundedFormula.Realize,
    realize_zero', realize_add', realize_mul', realize_succ', Fin.snoc] using h'

private theorem q4 (h : M ⊨ qAxiomFour) (x y : M) :
    Structure.funMap (L := ArithmeticLanguage) ArithmeticFunctions.add
      ![x, Structure.funMap (L := ArithmeticLanguage) ArithmeticFunctions.succ ![y] ] =
      Structure.funMap (L := ArithmeticLanguage) ArithmeticFunctions.succ
        ![Structure.funMap (L := ArithmeticLanguage) ArithmeticFunctions.add ![x, y] ] := by
  have h' := BoundedFormula.realize_all.mp (BoundedFormula.realize_all.mp h x) y
  simpa [qAxiomFour, eqF, tAdd, tSucc, bvar, BoundedFormula.Realize,
    realize_zero', realize_add', realize_mul', realize_succ', Fin.snoc] using h'

private theorem q5 (h : M ⊨ qAxiomFive) (x : M) :
    Structure.funMap (L := ArithmeticLanguage) ArithmeticFunctions.mul
      ![x, Structure.funMap (L := ArithmeticLanguage) ArithmeticFunctions.zero ![] ] =
      Structure.funMap (L := ArithmeticLanguage) ArithmeticFunctions.zero ![] := by
  have h' := BoundedFormula.realize_all.mp h x
  simpa [qAxiomFive, eqF, tMul, bvar, zeroTermBound, BoundedFormula.Realize,
    realize_zero', realize_add', realize_mul', realize_succ', Fin.snoc] using h'

private theorem q6 (h : M ⊨ qAxiomSix) (x y : M) :
    Structure.funMap (L := ArithmeticLanguage) ArithmeticFunctions.mul
      ![x, Structure.funMap (L := ArithmeticLanguage) ArithmeticFunctions.succ ![y] ] =
      Structure.funMap (L := ArithmeticLanguage) ArithmeticFunctions.add
        ![Structure.funMap (L := ArithmeticLanguage) ArithmeticFunctions.mul ![x, y], x] := by
  have h' := BoundedFormula.realize_all.mp (BoundedFormula.realize_all.mp h x) y
  simpa [qAxiomSix, eqF, tAdd, tMul, tSucc, bvar, BoundedFormula.Realize,
    realize_zero', realize_add', realize_mul', realize_succ', Fin.snoc] using h'

private theorem num_add (h3 : M ⊨ qAxiomThree) (h4 : M ⊨ qAxiomFour) (a b : ℕ) :
    Structure.funMap (L := ArithmeticLanguage) ArithmeticFunctions.add ![num M a, num M b] =
      num M (a + b) := by
  induction b with
  | zero => rw [num_zero, q3 h3, Nat.add_zero]
  | succ b ih => rw [num_succ, q4 h4, ih, ← Nat.add_assoc, num_succ]

private theorem num_mul (h3 : M ⊨ qAxiomThree) (h4 : M ⊨ qAxiomFour) (h5 : M ⊨ qAxiomFive)
    (h6 : M ⊨ qAxiomSix) (a b : ℕ) :
    Structure.funMap (L := ArithmeticLanguage) ArithmeticFunctions.mul ![num M a, num M b] =
      num M (a * b) := by
  induction b with
  | zero => rw [num_zero, q5 h5, Nat.mul_zero, num_zero]
  | succ b ih => rw [num_succ, q6 h6, ih, num_add h3 h4, Nat.mul_succ]

private theorem num_funMap (h3 : M ⊨ qAxiomThree) (h4 : M ⊨ qAxiomFour)
    (h5 : M ⊨ qAxiomFive) (h6 : M ⊨ qAxiomSix) :
    ∀ {l : ℕ} (f : ArithmeticLanguage.Functions l) (xs : Fin l → ℕ),
      Structure.funMap f (fun i => num M (xs i)) = num M (Structure.funMap f xs)
  | _, .zero, xs => by
    rw [show (fun i => num M (xs i)) = ![] from funext fun i => i.elim0]
    exact num_zero.symm
  | _, .succ, xs => by
    rw [show (fun i => num M (xs i)) = ![num M (xs 0)] from
      funext fun i => by fin_cases i; rfl]
    exact (num_succ (xs 0)).symm
  | _, .add, xs => by
    rw [show (fun i => num M (xs i)) = ![num M (xs 0), num M (xs 1)] from
      funext fun i => by fin_cases i <;> rfl]
    exact num_add h3 h4 _ _
  | _, .mul, xs => by
    rw [show (fun i => num M (xs i)) = ![num M (xs 0), num M (xs 1)] from
      funext fun i => by fin_cases i <;> rfl]
    exact num_mul h3 h4 h5 h6 _ _

/-- In a model of the recursion axioms of Q, a term evaluated at numerals is the numeral of its
value in `ℕ`. -/
private theorem realize_num (h3 : M ⊨ qAxiomThree) (h4 : M ⊨ qAxiomFour)
    (h5 : M ⊨ qAxiomFive) (h6 : M ⊨ qAxiomSix) {α : Type*}
    (t : ArithmeticLanguage.Term α) (e : α → ℕ) :
    t.realize (fun a => num M (e a)) = num M (t.realize e) := by
  induction t with
  | var a => rfl
  | func f ts ih =>
    simp only [Term.realize]
    rw [show (fun i => (ts i).realize fun a => num M (e a)) =
      fun i => num M ((ts i).realize e) from funext ih]
    exact num_funMap h3 h4 h5 h6 f _

end Numerals

/-! ### Diophantine sets are arithmetically definable -/

/-- An integer polynomial over `Unit ⊕ β` is the difference of the values of two arithmetic terms
in the `Unit` variable and finitely many variables of `β`. -/
private theorem exists_terms_of_isPoly {β : Type} {f : (Unit ⊕ β → ℕ) → ℤ}
    (hf : IsPoly f) :
    ∃ (s : Finset β) (t₁ t₂ : ArithmeticLanguage.Term (Unit ⊕ s)),
      ∀ v : Unit ⊕ β → ℕ, f v = ((t₁.realize (v ∘ Sum.map id Subtype.val) : ℕ) : ℤ) -
        ((t₂.realize (v ∘ Sum.map id Subtype.val) : ℕ) : ℤ) := by
  classical
  induction hf with
  | proj i =>
    cases i with
    | inl u => exact ⟨∅, Term.var (Sum.inl u), zeroTerm, fun v => by simp⟩
    | inr b =>
      exact ⟨{b}, Term.var (Sum.inr ⟨b, Finset.mem_singleton_self b⟩), zeroTerm, fun v => by simp⟩
  | const n =>
    refine ⟨∅, numT n.toNat, numT (-n).toNat, fun v => ?_⟩
    simp only [realize_numT]
    omega
  | sub _ _ ihf ihg =>
    obtain ⟨s₁, a₁, a₂, ha⟩ := ihf
    obtain ⟨s₂, b₁, b₂, hb⟩ := ihg
    let i₁ : Unit ⊕ s₁ → Unit ⊕ ↥(s₁ ∪ s₂) :=
      Sum.map id fun x => ⟨x, Finset.mem_union_left _ x.2⟩
    let i₂ : Unit ⊕ s₂ → Unit ⊕ ↥(s₁ ∪ s₂) :=
      Sum.map id fun x => ⟨x, Finset.mem_union_right _ x.2⟩
    refine ⟨s₁ ∪ s₂, addT (a₁.relabel i₁) (b₂.relabel i₂),
      addT (a₂.relabel i₁) (b₁.relabel i₂), fun v => ?_⟩
    have e₁ : (v ∘ Sum.map id Subtype.val) ∘ i₁ = v ∘ Sum.map id Subtype.val := by
      funext x; cases x <;> rfl
    have e₂ : (v ∘ Sum.map id Subtype.val) ∘ i₂ = v ∘ Sum.map id Subtype.val := by
      funext x; cases x <;> rfl
    simp only [realize_addT, Term.realize_relabel, e₁, e₂, ha, hb]
    push_cast
    ring
  | mul _ _ ihf ihg =>
    obtain ⟨s₁, a₁, a₂, ha⟩ := ihf
    obtain ⟨s₂, b₁, b₂, hb⟩ := ihg
    let i₁ : Unit ⊕ s₁ → Unit ⊕ ↥(s₁ ∪ s₂) :=
      Sum.map id fun x => ⟨x, Finset.mem_union_left _ x.2⟩
    let i₂ : Unit ⊕ s₂ → Unit ⊕ ↥(s₁ ∪ s₂) :=
      Sum.map id fun x => ⟨x, Finset.mem_union_right _ x.2⟩
    refine ⟨s₁ ∪ s₂,
      addT (mulT (a₁.relabel i₁) (b₁.relabel i₂)) (mulT (a₂.relabel i₁) (b₂.relabel i₂)),
      addT (mulT (a₁.relabel i₁) (b₂.relabel i₂)) (mulT (a₂.relabel i₁) (b₁.relabel i₂)),
      fun v => ?_⟩
    have e₁ : (v ∘ Sum.map id Subtype.val) ∘ i₁ = v ∘ Sum.map id Subtype.val := by
      funext x; cases x <;> rfl
    have e₂ : (v ∘ Sum.map id Subtype.val) ∘ i₂ = v ∘ Sum.map id Subtype.val := by
      funext x; cases x <;> rfl
    simp only [realize_addT, realize_mulT, Term.realize_relabel, e₁, e₂, ha, hb]
    push_cast
    ring

/-- **Diophantine sets are arithmetically definable.** For a Diophantine set `S` of natural
numbers there is an arithmetic formula `φ(x)` with one free variable such that `φ(n)` holds in
`ℕ` exactly when `n ∈ S`, and every structure in `Type` satisfying the axioms `x + 0 = x`,
`x + S y = S (x + y)`, `x * 0 = 0` and `x * S y = x * y + x` of Robinson's Q satisfies `φ` at the
value of the numeral `n̄` for every `n ∈ S`. The proof takes `φ` to be
`∃ y⃗, t₁(x, y⃗) = t₂(x, y⃗)` for two terms `t₁`, `t₂`. -/
theorem exists_formula_of_dioph {S : Set ℕ} (h : Dioph {v : Unit → ℕ | v () ∈ S}) :
    ∃ φ : ArithmeticLanguage.Formula Unit, (∀ x : ℕ, φ.Realize (fun _ => x) ↔ x ∈ S) ∧
      ∀ (M : Type) [ArithmeticLanguage.Structure M], M ⊨ qAxiomThree → M ⊨ qAxiomFour →
        M ⊨ qAxiomFive → M ⊨ qAxiomSix →
          ∀ x ∈ S, φ.Realize (fun _ => (numeral x).realize (default : Empty → M)) := by
  classical
  obtain ⟨β, p, hp⟩ := h
  obtain ⟨s, t₁, t₂, ht⟩ := exists_terms_of_isPoly p.2
  have key (x : ℕ) : x ∈ S ↔ ∃ u : s → ℕ, t₁.realize (Sum.elim (fun _ : Unit => x) u) =
      t₂.realize (Sum.elim (fun _ : Unit => x) u) := by
    have hx := hp (fun _ => x)
    simp only [Set.mem_ofPred_eq] at hx
    rw [hx]
    constructor
    · rintro ⟨t, h0⟩
      refine ⟨t ∘ (Subtype.val : s → β), ?_⟩
      have he : (Sum.elim (fun _ : Unit => x) t) ∘ Sum.map id (Subtype.val : s → β) =
          Sum.elim (fun _ : Unit => x) (t ∘ (Subtype.val : s → β)) := by
        funext y
        rcases y with _ | _ <;> rfl
      change p.1 _ = 0 at h0
      rw [ht, he, sub_eq_zero, Nat.cast_inj] at h0
      exact h0
    · rintro ⟨u, hu⟩
      refine ⟨fun b => if hb : b ∈ s then u ⟨b, hb⟩ else 0, ?_⟩
      have he : (Sum.elim (fun _ : Unit => x) fun b => if hb : b ∈ s then u ⟨b, hb⟩ else 0) ∘
          Sum.map id Subtype.val = Sum.elim (fun _ : Unit => x) u := by
        funext y
        rcases y with _ | ⟨b, hb⟩
        · rfl
        · simp [hb]
      change p.1 _ = 0
      rw [ht, he, hu, sub_self]
  refine ⟨(t₁.equal t₂).iExs s, fun x => ?_, fun M _ h3 h4 h5 h6 x hx => ?_⟩
  · rw [Formula.realize_iExs, key]
    simp only [Formula.realize_equal]
  · obtain ⟨u, hu⟩ := (key x).mp hx
    rw [Formula.realize_iExs]
    refine ⟨fun j => num M (u j), ?_⟩
    have he : (Sum.elim (fun _ : Unit => (numeral x).realize (default : Empty → M))
        fun j => num M (u j)) = fun a => num M (Sum.elim (fun _ : Unit => x) u a) := by
      funext a
      rcases a with _ | _ <;> rfl
    rw [Formula.realize_equal, he, realize_num h3 h4 h5 h6, realize_num h3 h4 h5 h6, hu]

/-! ### The sentence `∃ x, x = m ∧ φ(x)` and its code -/

/-- The code (`Cslib.Logic.ChurchWanted.codeTerm`) of the numeral `n` in a context with one bound
variable. -/
def numeralCode : ℕ → ℕ
  | 0 => Nat.pair 2 (Nat.pair 0 0)
  | n + 1 => Nat.pair 2 (Nat.pair 1 (Nat.pair 0 (numeralCode n)))

theorem codeTerm_numeral (n : ℕ) :
    ChurchWanted.codeTerm
      ((numeral n).relabel Sum.inl : ArithmeticLanguage.Term (Empty ⊕ Fin 1)) =
      numeralCode n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [numeral, succTerm, Term.relabel, ChurchWanted.codeTerm, numeralCode]
    simp [ChurchWanted.codeTuple, ChurchWanted.codeFun, ← ih]

/-- The code of the sentence `∃ x, x = m ∧ φ(x)` (`existsEq φ m`) when `c` is the code of
`φ`. -/
@[irreducible] def existsCode (c m : ℕ) : ℕ :=
  Nat.pair 2 (Nat.pair (Nat.pair 3 (Nat.pair 2 (Nat.pair
    (Nat.pair 2 (Nat.pair (Nat.pair 2 (Nat.pair (Nat.pair 1 (Nat.pair (Nat.pair 1 0)
      (numeralCode m))) (Nat.pair 2 (Nat.pair c 0)))) 0)) 0))) 0)

/-- The sentence `∃ x, x = m ∧ φ(x)` for a formula `φ` with one bound variable, written with
implication and falsum as Mathlib's `⊓` and `∃` unfold. -/
def existsEq (φ : ArithmeticLanguage.BoundedFormula Empty 1) (m : ℕ) :
    ArithmeticLanguage.Sentence :=
  ((((BoundedFormula.equal (Term.var (Sum.inr 0)) ((numeral m).relabel Sum.inl)).imp
    (φ.imp .falsum)).imp .falsum).imp .falsum).all.imp .falsum

theorem existsEq_eq (φ : ArithmeticLanguage.BoundedFormula Empty 1) (m : ℕ) :
    existsEq φ m = ((Term.var (Sum.inr 0)).bdEqual ((numeral m).relabel Sum.inl) ⊓ φ).ex :=
  rfl

/-- The code of `∃ x, x = m ∧ φ(x)` is `existsCode` of the code of `φ` and `m`. -/
theorem codeSentence_existsEq (φ : ArithmeticLanguage.BoundedFormula Empty 1) (m : ℕ) :
    ChurchWanted.codeSentence (existsEq φ m) = existsCode (ChurchWanted.codeFormula φ) m := by
  simp only [existsEq, ChurchWanted.codeSentence, ChurchWanted.codeFormula,
    ChurchWanted.codeTerm, codeTerm_numeral, existsCode, Fin.val_zero]

/-- `∃ x, x = m ∧ φ(x)` holds in a structure exactly when `φ` holds at the value of the numeral
`m̄`. -/
theorem realize_existsEq {M : Type*} [ArithmeticLanguage.Structure M]
    (φ : ArithmeticLanguage.BoundedFormula Empty 1) (m : ℕ) :
    (M ⊨ existsEq φ m) ↔
      φ.Realize default (fun _ => (numeral m).realize (default : Empty → M)) := by
  have hs (xs : Fin 0 → M) (a : M) : (Fin.snoc xs a : Fin 1 → M) = fun _ => a := by
    funext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  have hn (v : Empty → M) : (numeral m).realize v = (numeral m).realize default := by
    rw [Subsingleton.elim v default]
  have hφ (v : Empty → M) (xs : Fin 1 → M) : φ.Realize v xs ↔ φ.Realize default xs := by
    rw [Subsingleton.elim v default]
  rw [Sentence.Realize, Formula.Realize, existsEq_eq, BoundedFormula.realize_ex]
  simp only [hs, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, Term.realize_var,
    Term.realize_relabel, Sum.elim_inr, hn]
  constructor
  · rintro ⟨a, ha, h⟩
    subst ha
    exact (hφ _ _).mp h
  · intro h
    exact ⟨_, rfl, (hφ _ _).mpr h⟩

/-- `numeralCode` is primitive recursive. -/
theorem primrec_numeralCode : Primrec numeralCode := by
  have h : Primrec (Nat.rec (motive := fun _ => ℕ) (Nat.pair 2 (Nat.pair 0 0))
      fun _ r => Nat.pair 2 (Nat.pair 1 (Nat.pair 0 r))) :=
    Primrec.nat_rec₁ _ (Primrec₂.natPair.comp (Primrec.const 2)
      (Primrec₂.natPair.comp (Primrec.const 1)
        (Primrec₂.natPair.comp (Primrec.const 0) Primrec.snd)))
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [numeralCode, ← ih]

/-- `existsCode` is primitive recursive. -/
theorem primrec_existsCode : Primrec₂ existsCode := by
  have P := Primrec₂.natPair
  have c : ∀ k : ℕ, Primrec fun _ : ℕ × ℕ => k := fun k => Primrec.const k
  unfold existsCode
  exact P.comp (c 2) <| P.comp (P.comp (c 3) <| P.comp (c 2) <| P.comp
    (P.comp (c 2) <| P.comp (P.comp (c 2) <| P.comp (P.comp (c 1) <| P.comp
      (P.comp (c 1) (c 0)) (primrec_numeralCode.comp Primrec.snd))
      (P.comp (c 2) (P.comp Primrec.fst (c 0)))) (c 0)) (c 0)) (c 0)

end Cslib.Logic.FOL.Arithmetic
