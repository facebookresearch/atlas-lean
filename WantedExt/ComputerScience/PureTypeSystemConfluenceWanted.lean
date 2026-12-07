/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.LambdaCalculus.PTS.Syntax
public import Mathlib.Logic.Relation

/-! # Confluence of β-reduction on pure type system pseudo-terms -/

public section

namespace Cslib.Languages.LambdaCalculus.PTS

universe u

/-- **Church–Rosser for pure type system pseudo-terms and its constructor corollaries.**
For an arbitrary type `S` of sorts and scope `n`, compatible β-reduction is confluent;
β-conversion is equivalent to having a common reduct; convertible Π-products have convertible
domains and bodies; distinct sorts are not convertible; and a sort is not convertible to a
Π-product. The terms are well-scoped de Bruijn pseudo-terms, so bound-variable names are
irrelevant, and the statement includes open and untypable terms. Reduction includes the type
annotations of λ-abstractions and both components of Π-products.

Sources: H. Barendregt and E. Barendsen, *Introduction to Lambda Calculus*, revised edition
(2000), Chapter 4, Theorem 4.9 and Corollaries 4.11
(https://www.cse.chalmers.se/research/group/logic/TypesSS05/Extra/geuvers.pdf);
H. Geuvers, *Introduction to Type Theory*, Definition 36
(https://www.cs.ru.nl/~herman/PUBS/IntroTT-improved.pdf); and H. P. Barendregt,
*Lambda calculi with types*, in *Handbook of Logic in Computer Science*, Vol. 2 (1992), §5.2.
The untyped Church–Rosser theorem extends to these annotated binders by reducing their
annotations along with the other subterms. -/
theorem_wanted betaReduction_churchRosser {S : Type u} (n : ℕ) :
    (∀ (M N₁ N₂ : Tm S n)
      (h₁ : Relation.ReflTransGen Step M N₁) (h₂ : Relation.ReflTransGen Step M N₂),
      Relation.Join (Relation.ReflTransGen Step) N₁ N₂) ∧
    (∀ (M N : Tm S n),
      Conv M N ↔ Relation.Join (Relation.ReflTransGen Step) M N) ∧
    (∀ (A A' : Tm S n) (B B' : Tm S (n + 1))
      (hPi : Conv (.pi A B) (.pi A' B')), Conv A A' ∧ Conv B B') ∧
    (∀ (s t : S) (hst : s ≠ t), ¬ Conv (Tm.const s : Tm S n) (.const t)) ∧
    (∀ (s : S) (A : Tm S n) (B : Tm S (n + 1)),
      ¬ Conv (Tm.const s : Tm S n) (.pi A B))

end Cslib.Languages.LambdaCalculus.PTS
