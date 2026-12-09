/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.ArithmeticalHierarchy
public import CSLibExt.Computability.Decidability.Degrees

@[expose] public section

set_option autoImplicit false

namespace Cslib.AnalyticalHierarchyWanted

/-- Natural-number tuples use the library's primitive recursive vector coding. -/
def tupleCode {k : ℕ} (xs : Fin k → ℕ) : ℕ :=
  Encodable.encode (List.Vector.ofFn xs)

/-- A predicate on effectively coded objects, regarded as a set of naturals. -/
def codedPredicate {α : Type} [Primcodable α] (R : α → Prop) (n : ℕ) : Prop :=
  ∃ a : α, Encodable.encode a = n ∧ R a

/-- The set of codes of tuples satisfying a relation. -/
def codedTuplePredicate {k : ℕ} (R : (Fin k → ℕ) → Prop) (n : ℕ) : Prop :=
  ∃ xs : Fin k → ℕ, tupleCode xs = n ∧ R xs

/-- A finite family of function oracles, joined by pairing the index and query. -/
def joinedOracle {m : ℕ} (fs : Fin m → ℕ → ℕ) (q : ℕ) : Option ℕ :=
  if h : q.unpair.1 < m then some (fs ⟨q.unpair.1, h⟩ q.unpair.2) else some 0

/-- One fixed oracle program computes the total characteristic function for every assignment
of the function and number arguments. -/
def OracleComputable {m k : ℕ}
    (S : (Fin m → ℕ → ℕ) → (Fin k → ℕ) → Prop) : Prop :=
  open Classical in
  ∃ c : Decidability.OracleCode, ∀ fs xs,
    Decidability.oracleEval (joinedOracle fs) c (tupleCode xs) =
      Part.some (if S fs xs then 1 else 0)

/-- Quantifier polarity. -/
inductive Quantifier where
  | existential
  | universal
  deriving DecidableEq

/-- Predicate forms with `m` free function variables and `k` free number variables.
Each binder appends a fresh variable; thus every matrix variable beyond the free variables
is bound exactly once, and function and number binders may occur in any order. -/
inductive PredicateForm : ℕ → ℕ → Type where
  | matrix {m k : ℕ} (S : (Fin m → ℕ → ℕ) → (Fin k → ℕ) → Prop)
      (computable : OracleComputable S) : PredicateForm m k
  | existsFunction {m k : ℕ} : PredicateForm (m + 1) k → PredicateForm m k
  | forallFunction {m k : ℕ} : PredicateForm (m + 1) k → PredicateForm m k
  | existsNumber {m k : ℕ} : PredicateForm m (k + 1) → PredicateForm m k
  | forallNumber {m k : ℕ} : PredicateForm m (k + 1) → PredicateForm m k

/-- Interpret the prefix over all functions `ℕ → ℕ` and all natural numbers. -/
def PredicateForm.eval {m k : ℕ} :
    PredicateForm m k → (Fin m → ℕ → ℕ) → (Fin k → ℕ) → Prop
  | .matrix S _, fs, xs => S fs xs
  | .existsFunction p, fs, xs => ∃ f : ℕ → ℕ, p.eval (Fin.snoc fs f) xs
  | .forallFunction p, fs, xs => ∀ f : ℕ → ℕ, p.eval (Fin.snoc fs f) xs
  | .existsNumber p, fs, xs => ∃ x : ℕ, p.eval fs (Fin.snoc xs x)
  | .forallNumber p, fs, xs => ∀ x : ℕ, p.eval fs (Fin.snoc xs x)

/-- Function quantifiers have type 1; number quantifiers have type 0. -/
def PredicateForm.prefix {m k : ℕ} : PredicateForm m k → List (Quantifier × ℕ)
  | .matrix _ _ => []
  | .existsFunction p => (.existential, 1) :: p.prefix
  | .forallFunction p => (.universal, 1) :: p.prefix
  | .existsNumber p => (.existential, 0) :: p.prefix
  | .forallNumber p => (.universal, 0) :: p.prefix

/-- Delete the type-0 quantifiers. -/
def PredicateForm.reducedPrefix {m k : ℕ} (p : PredicateForm m k) : List Quantifier :=
  (p.prefix.filter (fun q => q.2 == 1)).map Prod.fst

/-- Count changes of polarity between successive quantifiers. -/
def alternations : List Quantifier → ℕ
  | [] => 0
  | [_] => 0
  | q :: r :: qs => (if q = r then 0 else 1) + alternations (r :: qs)

/-- The form defines the relation with no free function arguments. -/
def Defines {l : ℕ} (p : PredicateForm 0 l) (R : (Fin l → ℕ) → Prop) : Prop :=
  ∀ xs, R xs ↔ p.eval Fin.elim0 xs

/-- All finite levels of the existing arithmetical hierarchy. -/
def Arithmetical {l : ℕ} (R : (Fin l → ℕ) → Prop) : Prop :=
  ∃ n : ℕ, Decidability.IsSigma n (codedTuplePredicate R) ∨
    Decidability.IsPi n (codedTuplePredicate R)

/-- A positive analytical level is specified by its first function quantifier and
its exact number of alternations. -/
def HasLevelForm {l : ℕ} (q : Quantifier) (n : ℕ) (R : (Fin l → ℕ) → Prop) : Prop :=
  ∃ p : PredicateForm 0 l, Defines p R ∧ p.reducedPrefix.head? = some q ∧
    alternations p.reducedPrefix = n

/-- The analytical hierarchy, including its hardness and completeness predicates. -/
structure AnalyticalHierarchy where
  isAnalytical : (l : ℕ) → ((Fin l → ℕ) → Prop) → Prop
  isSigma : (l : ℕ) → ℕ → ((Fin l → ℕ) → Prop) → Prop
  isPi : (l : ℕ) → ℕ → ((Fin l → ℕ) → Prop) → Prop
  sigmaHard : ℕ → (ℕ → Prop) → Prop
  piHard : ℕ → (ℕ → Prop) → Prop
  sigmaComplete : ℕ → (ℕ → Prop) → Prop
  piComplete : ℕ → (ℕ → Prop) → Prop
  analytical_iff : ∀ (l : ℕ) (R : (Fin l → ℕ) → Prop),
    isAnalytical l R ↔ ComputablePred (codedTuplePredicate R) ∨
      ∃ p : PredicateForm 0 l, Defines p R
  sigma_zero : ∀ (l : ℕ) (R : (Fin l → ℕ) → Prop), isSigma l 0 R ↔ Arithmetical R
  pi_zero : ∀ (l : ℕ) (R : (Fin l → ℕ) → Prop), isPi l 0 R ↔ Arithmetical R
  sigma_succ : ∀ (l n : ℕ) (R : (Fin l → ℕ) → Prop),
    isSigma l (n + 1) R ↔ HasLevelForm .existential n R
  pi_succ : ∀ (l n : ℕ) (R : (Fin l → ℕ) → Prop),
    isPi l (n + 1) R ↔ HasLevelForm .universal n R
  sigmaHard_iff : ∀ (n : ℕ) (B : ℕ → Prop), sigmaHard n B ↔
    ∀ A : ℕ → Prop, isSigma 1 n (fun xs => A (xs 0)) → OneOneReducible A B
  piHard_iff : ∀ (n : ℕ) (B : ℕ → Prop), piHard n B ↔
    ∀ A : ℕ → Prop, isPi 1 n (fun xs => A (xs 0)) → OneOneReducible A B
  sigmaComplete_iff : ∀ (n : ℕ) (B : ℕ → Prop), sigmaComplete n B ↔
    isSigma 1 n (fun xs => B (xs 0)) ∧ sigmaHard n B
  piComplete_iff : ∀ (n : ℕ) (B : ℕ → Prop), piComplete n B ↔
    isPi 1 n (fun xs => B (xs 0)) ∧ piHard n B

/-- **The analytical hierarchy.** Supply the classes of analytical relations and the
classes `Σ¹ₙ` and `Π¹ₙ`, with their 1-hardness and 1-completeness predicates. Predicate
forms quantify over natural numbers and arbitrary functions `ℕ → ℕ`, in any order,
over a uniformly oracle-computable matrix. The reduced prefix retains only function
quantifiers. At level `n + 1` it begins existentially or universally, respectively,
and has exactly `n` alternations. Both level-zero classes consist of all arithmetical
relations, using `Cslib.Decidability.IsSigma` and `Cslib.Decidability.IsPi`.

The oracle-program model is the existing `OracleCode` and `oracleEval`, with the
function oracles joined by `Nat.pair`. Tuple relations use the existing primitive
recursive vector coding; other effectively coded finite objects can be represented by
`codedPredicate`. The existing `OneOneReducible` requires a total computable injective
function and equality with the inverse image. Hardness requires reduction of every
member of the class; completeness additionally requires membership.

Source: O. Finkel, "Three applications to rational relations of the high undecidability
of the infinite Post correspondence problem in a regular ω-language",
International Journal of Foundations of Computer Science 23(7):1481–1497 (2012),
doi:10.1142/S0129054112400606; arXiv:1107.5886v1, Definitions 2.2–2.5 and the
1-reduction and completeness definitions in Section 2. -/
def_wanted analyticalHierarchy : AnalyticalHierarchy

end Cslib.AnalyticalHierarchyWanted
