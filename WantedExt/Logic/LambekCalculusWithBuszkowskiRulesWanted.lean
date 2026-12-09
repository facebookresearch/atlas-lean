/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Basic

@[expose] public section

namespace MathlibExt.Logic.LambekCalculusWithBuszkowskiRulesWanted

inductive Formula : Type where
  | prim (k : ℕ) : Formula
  | over (B A : Formula) : Formula
  | under (A B : Formula) : Formula
  deriving DecidableEq

inductive BuszkowskiRule : Type where
  | b1 (p q r : ℕ) : BuszkowskiRule
  | b2 (p q r : ℕ) : BuszkowskiRule
  deriving DecidableEq

def OverOnly : Formula → Prop
  | .prim _ => True
  | .over B A => OverOnly B ∧ OverOnly A
  | .under _ _ => False

inductive Derivation (Rs : Finset BuszkowskiRule) (allowUnder : Bool) :
    List Formula → Formula → Prop where
  | ax (A : Formula) : Derivation Rs allowUnder [A] A
  | leftOver {Γ Δ₁ Δ₂ : List Formula} {A B C : Formula} :
      Derivation Rs allowUnder Γ A → Derivation Rs allowUnder (Δ₁ ++ B :: Δ₂) C →
      Derivation Rs allowUnder (Δ₁ ++ .over B A :: Γ ++ Δ₂) C
  | rightOver {Γ : List Formula} {A B : Formula} :
      Derivation Rs allowUnder (Γ ++ [A]) B → Derivation Rs allowUnder Γ (.over B A)
  | leftUnder {Γ Δ₁ Δ₂ : List Formula} {A B C : Formula} :
      allowUnder = true →
      Derivation Rs allowUnder Γ A → Derivation Rs allowUnder (Δ₁ ++ B :: Δ₂) C →
      Derivation Rs allowUnder (Δ₁ ++ Γ ++ .under A B :: Δ₂) C
  | rightUnder {Γ : List Formula} {A B : Formula} :
      allowUnder = true →
      Derivation Rs allowUnder (A :: Γ) B → Derivation Rs allowUnder Γ (.under A B)
  | b1 {Γ₁ Γ₂ : List Formula} {p q r : ℕ} :
      BuszkowskiRule.b1 p q r ∈ Rs →
      Derivation Rs allowUnder Γ₁ (.prim p) → Derivation Rs allowUnder Γ₂ (.prim q) →
      Derivation Rs allowUnder (Γ₁ ++ Γ₂) (.prim r)
  | b2 {Γ : List Formula} {p q r : ℕ} :
      BuszkowskiRule.b2 p q r ∈ Rs →
      Derivation Rs allowUnder (Γ ++ [.prim q]) (.prim p) →
      Derivation Rs allowUnder Γ (.prim r)

/-- The Lambek calculi `L* + Rs` and its right-division fragment `L*_/ + Rs`, extended by
a finite set `Rs` of Buszkowski rules. Formulas are `Formula` with primitive types `ℕ`;
`over B A` is `B/A` and `under A B` is `A\B`. `P.1 Γ A` holds exactly when the sequent
`Γ → A` is derivable from the identity axiom `[A] → A` for every formula `A`, the four
division rules, and the rules in `Rs`: `(/→)`: from `Γ → A` and `Δ₁, B, Δ₂ → C` derive
`Δ₁, B/A, Γ, Δ₂ → C`; `(→/)`: from `Γ, A → B` derive `Γ → B/A`; `(\→)`: from `Γ → A`
and `Δ₁, B, Δ₂ → C` derive `Δ₁, Γ, A\B, Δ₂ → C`; `(→\)`: from `A, Γ → B` derive
`Γ → A\B`. `P.2 Γ A` holds exactly when `Γ` and `A` use only right division `/` and
`Γ → A` is derivable without the two `\` rules. There is no primitive cut rule. Each
Buszkowski rule fixes primitives `p q r`, with premises `Γ₁ → p`, `Γ₂ → q` and conclusion
`Γ₁, Γ₂ → r` (`B₁`), or premise `Γ, q → p` and conclusion `Γ → r` (`B₂`), over possibly
empty antecedents.

Source: M. Kanovich, S. Kuznetsov and A. Scedrov, "Undecidability of the Lambek calculus
with a relevant modality", Formal Grammar 2015/2016, LNCS 9804 (2016), pp. 240–256,
doi:10.1007/978-3-662-53042-9_14; arXiv:1601.06303v4, §1, pp. 1–2 and §3, pp. 5 and 10,
https://arxiv.org/abs/1601.06303v4. -/
public def_wanted lambekCalculusWithBuszkowskiRules (Rs : Finset BuszkowskiRule) :
    { P : (List Formula → Formula → Prop) × (List Formula → Formula → Prop) //
      (∀ Γ A, P.1 Γ A ↔ Derivation Rs true Γ A) ∧
      (∀ Γ A, P.2 Γ A ↔
        (OverOnly A ∧ (∀ B ∈ Γ, OverOnly B) ∧ Derivation Rs false Γ A)) }

end MathlibExt.Logic.LambekCalculusWithBuszkowskiRulesWanted
