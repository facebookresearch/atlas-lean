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
# Typability and principal type schemes under an unchanged context

Two results of Damas and Milner about a typing context `Γ` that is not instantiated, stated
here with their proofs deferred.

The first characterizes typability in `Γ` itself. When the free type variables of `Γ` lie below
the fresh-variable counter, an expression `e` has a monotype in `Γ` exactly when Algorithm W
succeeds on `Γ` and `e` with an answer `(s, τ, n')` and some substitution restores `Γ` after `s`
on the free type variables of `Γ`. This is the form used here of the first corollary of the
completeness theorem of Damas and Milner: whether `e` has a type under `Γ` is decided through
Algorithm W.

The second is their second corollary: an expression with a type scheme in `Γ` has a principal
type scheme in `Γ`. No criterion is stated for obtaining the principal scheme from the answer of
Algorithm W through a context-restoring substitution; which restoring substitution is most
general remains open, and an arbitrary restoring substitution does not give a principal
scheme.

## References

- L. Damas, R. Milner, *Principal type-schemes for functional programs*, POPL 1982:
  Proposition 2, Proposition 4, and the theorem on the completeness of Algorithm W in Section 7
  with its two corollaries.
-/

public section

namespace Cslib.HindleyMilner

open Cslib.Unification

universe u

variable {B : Type u} [DecidableEq B]

/-- **Typability under an unchanged context.** Let $\Gamma$ be a typing context and $n$ a
natural number such that every free type variable of $\Gamma$ is less than $n$, and let $e$ be
an expression. Then $e$ has a monotype in $\Gamma$ itself if and only if Algorithm W, run on
$\Gamma$ and $e$ with fresh-variable counter $n$, succeeds with a substitution $s$, a monotype
$\tau$ and a counter $n'$, and some substitution $r$ restores $\Gamma$ after $s$, that is,
$r(s(\alpha)) = \alpha$ for every free type variable $\alpha$ of $\Gamma$. -/
theorem_wanted exists_hasType_iff_W_restores {Γ : Ctx B} {e : Expr} {n : ℕ}
    (hΓ : ∀ z ∈ Γ.ftv, z < n) :
    (∃ τ', HasType Γ e τ') ↔
      ∃ s τ n', W Γ e n = some (s, τ, n') ∧ ∃ r, Restores Γ s r

/-- **Existence of principal type schemes.** If an expression $e$ has a type scheme in a typing
context $\Gamma$, then it has a principal type scheme in $\Gamma$: a scheme of $e$ in $\Gamma$ of
which every scheme of $e$ in $\Gamma$ is a generic instance (Damas and Milner, second corollary
of the completeness of Algorithm W). -/
theorem_wanted exists_isPrincipalScheme {Γ : Ctx B} {e : Expr}
    (h : ∃ σ, HasScheme Γ e σ) : ∃ σ₀, IsPrincipalScheme Γ e σ₀

end Cslib.HindleyMilner
