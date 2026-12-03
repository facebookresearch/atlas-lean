/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Logic.ActionLogic
public import Batteries.Util.ProofWanted

/-!
# Metatheorems for action logic

Source: S. Kuznetsov, “Action Logic is Undecidable” (doi:10.1145/3445810). Page references are to
the [author's version](https://arxiv.org/abs/1912.11273v1). These are deferred statements; no
production result uses them.
-/

@[expose] public section

namespace MathlibExt.ActionLogic

universe u

variable {V : Type u}

/-- **Completeness.** Let `s` be MALC, ACT, or ACTω. If the ordered product of `Γ` is at most
`a`'s value under every valuation in every `s`-model whose carrier is in the universe of variables
`V`, then `Γ ⊢ a` has a derivation in `s`. The empty product is `1`. The model classes are,
respectively, residuated lattices with bottom and monoid unit, action lattices, and star-continuous
action lattices. Kuznetsov, “Action Logic is Undecidable”, §1.2, p. 5 (Lindenbaum–Tarski). -/
public theorem_wanted complete {s : System} {Γ : List (Formula V s.hasStar)} {a} :
    Valid.{u, u} s Γ a → Derives s Γ a

/-- **Admissibility of cut in ACTω.** If `P ⊢ a` and `Γ, a, Δ ⊢ c` are derivable in ACTω,
then `Γ, P, Δ ⊢ c` is derivable there without a primitive cut rule. The lists `P`, `Γ`, and `Δ`
may be empty; insertion preserves their order. Kuznetsov, “Action Logic is Undecidable”, §1.2,
p. 5, credits E. Palka, “An infinitary sequent system for the equational theory of ∗-continuous
action lattices”, *Fundamenta Informaticae* 78(2), 2007, pp. 295–309. -/
public theorem_wanted omega_cut {Γ Δ P : List (Formula V true)} {a c} :
    Derives .omega P a → Derives .omega (Γ ++ a :: Δ) c → Derives .omega (Γ ++ P ++ Δ) c

/-- **Syntactic inclusion of ACT in ACTω.** For every sequent in their common language, if
`Γ ⊢ a` is derivable in ACT, then the same sequent is derivable in ACTω. This direction follows
from ACT soundness, restriction to star-continuous action lattices, and ACTω completeness;
it does not assert the converse. Kuznetsov, “Action Logic is Undecidable”, §1.1, p. 3 (model
classes), and §1.2, p. 5 (soundness and completeness). -/
public theorem_wanted act_subset_omega {Γ : List (Formula V true)} {a} :
    Derives .act Γ a → Derives .omega Γ a

end MathlibExt.ActionLogic
