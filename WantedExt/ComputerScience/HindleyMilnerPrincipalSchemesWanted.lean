/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.LambdaCalculus.HindleyMilner.PrincipalSchemes

/-!
# Principal type schemes under an unchanged context

The second corollary of the completeness theorem of Damas and Milner, for a typing context `Γ`
that is not instantiated, stated here with its proof deferred: an expression with a type scheme
in `Γ` has a principal type scheme in `Γ`. The characterization of typability in `Γ` through
Algorithm W, the form used here of their first corollary, is proved as
`exists_hasType_iff_W_restores` in
`CSLibExt.Languages.LambdaCalculus.HindleyMilner.PrincipalSchemes`.

Two steps lead from an answer `(s, τ, n')` of Algorithm W, run on `Γ` and `e` at a counter
above the free type variables of `Γ`, to a principal scheme. Neither is formalized here.

1. Restorers. If some substitution restores `Γ` after `s`, then `s` sends the free type
   variables of `Γ` injectively to type variables: no substitution sends a constant or an arrow
   type to a type variable, and two free type variables sent to the same type variable cannot
   both be restored. Sending each image variable back to its free type variable extends to an
   injective renaming of all type variables, for example a permutation, and this renaming
   restores `Γ` after `s`. Every restoring substitution factors through it by a substitution
   that fixes the free type variables of `Γ`, so it is a most general restorer.
2. Principality. Generalizing the image of `τ` under that most general restorer gives a
   principal type scheme of `e` in `Γ`. Step 1 alone does not give this. The argument also uses
   the completeness of Algorithm W at the identity instance (`W_complete`), which presents every
   monotype of `e` in `Γ` as the image of `τ` under a restoring substitution, and the reverse
   direction of `exists_hasType_iff_W_restores`, which types the image of `τ` under the most
   general restorer. This implication, that Algorithm W at a counter above the free type
   variables of `Γ` yields a principal type scheme in the unchanged context, is the remaining
   content of the wanted theorem below, which states its consequence: a principal type scheme
   exists.

An arbitrary restoring substitution does not give a principal scheme (the substitution `natR` in
the tests of `PrincipalSchemes`).

## References

- L. Damas, R. Milner, *Principal type-schemes for functional programs*, POPL 1982: Section 7,
  the completeness theorem of Algorithm W and its second corollary.
-/

public section

namespace Cslib.HindleyMilner

open Cslib.Unification

universe u

variable {B : Type u}

/-- **Existence of principal type schemes.** If an expression $e$ has a type scheme in a typing
context $\Gamma$, then it has a principal type scheme in $\Gamma$: a scheme of $e$ in $\Gamma$ of
which every scheme of $e$ in $\Gamma$ is a generic instance (Damas and Milner, second corollary
of the completeness of Algorithm W). -/
theorem_wanted exists_isPrincipalScheme {Γ : Ctx B} {e : Expr}
    (h : ∃ σ, HasScheme Γ e σ) : ∃ σ₀, IsPrincipalScheme Γ e σ₀

end Cslib.HindleyMilner
