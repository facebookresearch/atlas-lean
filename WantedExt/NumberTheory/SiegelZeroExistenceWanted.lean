/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.NumberTheory.SiegelZeroExistenceWanted

/-!
# Siegel zeros

Clause list:
1. Quantifier domain: Dirichlet L-functions attached to a real (quadratic)
   exceptional character (exceptional-character framework), using Mathlib's
   canonical `DirichletCharacter ℂ q` and `χ.LFunction`.
2. Character hypothesis: primitive (`χ.IsPrimitive`), nonprincipal (`χ ≠ 1`),
   real-valued (`(χ n).im = 0` for all `n`), modulus `q` with `[NeZero q]`.
3. L-function hypothesis: Mathlib's `DirichletCharacter.LFunction` (the
   analytic continuation of the Dirichlet series; entire for nonprincipal
   characters), with no bespoke character or continuation records.
4. Zero hypothesis: the zero is real, identified with a real number `β`.
5. Location side condition: near `s = 1`, in the nontrivial range violating
   the Generalized Riemann Hypothesis, formalized as `1 / 2 < β ∧ β < 1`.
6. Vanishing condition: `χ.LFunction β = 0`.
Context only (evidence, not binders): consequences for primes in arithmetic
progressions, Siegel lower bounds, Deuring–Heilbronn repulsion,
and at-most-one-exception principles.
-/

/-- The statement that there are `q` with `NeZero q`, a primitive Dirichlet character `χ ≠ 1`
modulo `q` with `(χ n).im = 0` for every `n : ℕ`, and a real `β` with `1 / 2 < β < 1` and
`χ.LFunction β = 0` (Mathlib's `DirichletCharacter ℂ q` and `χ.LFunction`). -/
def conjecture : Prop :=
  ∃ (q : ℕ), ∃ (_ : NeZero q), ∃ (χ : DirichletCharacter ℂ q), χ.IsPrimitive ∧
    χ ≠ 1 ∧
    (∀ n : ℕ, (χ n).im = 0) ∧
    ∃ β : ℝ, (1 / 2 : ℝ) < β ∧ β < 1 ∧ χ.LFunction (β : ℂ) = 0

/-- The statement that there are `D > 0`, a primitive Dirichlet character `χ` modulo `D` with
`(χ a).im = 0` for every `a : ZMod D`, and reals `β`, `η` with `2 ≤ η`,
`β = 1 - 1 / (η * log D)`, `β ≠ 1` and `χ.LFunction β = 0`.

Sachpazis writes: "A Landau-Siegel zero, often just called a Siegel zero, is a real number β
associated to a real primitive Dirichlet character χ modulo D ⩾ 2 such that L(β,χ)=0 and
β=1-1/(η log D) for some η ⩾ 2. The number η is called the quality of the Landau-Siegel zero β".

Source: S. Sachpazis, Primes in arithmetic progressions under the presence of Landau–Siegel zeroes,
J. London Math. Soc. (2) 114 (2026), no. 4, e70741, https://doi.org/10.1112/jlms.70741, Introduction
(quoted from arXiv:2511.16452v2, p. 2). -/
def landauSiegelZeroExistence : Prop :=
  ∃ (D : ℕ) (hD : 0 < D) (χ : DirichletCharacter ℂ D) (β η : ℝ),
      χ.IsPrimitive ∧
      (∀ a : ZMod D, (χ a).im = 0) ∧
      2 ≤ η ∧
      β = 1 - 1 / (η * Real.log (D : ℝ)) ∧
      β ≠ 1 ∧
      @DirichletCharacter.LFunction D ⟨hD.ne'⟩ χ (β : ℂ) = 0

/--
The negation of `conjecture`, as a statement: there are no `q` with `NeZero q`, primitive
Dirichlet character `χ ≠ 1` modulo `q` with `(χ n).im = 0` for every `n : ℕ`, and real `β` with
`1 / 2 < β < 1` and `χ.LFunction β = 0`.

Iwaniec (2006, p. 97), on the real exceptional character, writes: "In this article I will tell the
story how the existence or the non-existence of such a character shaped developments in arithmetic",
and: "after powerful researchers made serious attacks on the beast and got painfully defeated, it is
now understandable that these people consider the problem to be as hard as the GRH itself." Conrey
and Soundararajan (2002; arXiv:math/0111013, abstract) "show that for a positive proportion of real
primitive Dirichlet characters chi, the associated Dirichlet L-function L(s,chi) has no zeros on the
positive real axis." Sachpazis (2026, Introduction) writes: "Even though it is widely believed that
Landau-Siegel zeroes are unlikely to exist, their improbable presence can have intriguing
implications." In an untitled, undated announcement (unrefereed), Levent Alpöge writes: "I believe I
have, working with Claude, discovered a proof of the Riemann Hypothesis. In fact, the method easily
extends much further, resolving the so-called Generalized Riemann Hypothesis". He adds: "I decided
to only present Lean."

Source: H. Iwaniec, Conversations on the exceptional character, in Analytic Number Theory (A.
Perelli and C. Viola, eds.), Lecture Notes in Math. 1891, Springer, 2006, 97–132,
https://doi.org/10.1007/978-3-540-36364-4_3, §1; J. B. Conrey and K. Soundararajan, Real zeros of
quadratic Dirichlet L-functions, Invent. Math. 150 (2002), no. 1, 1–44,
https://doi.org/10.1007/s00222-002-0227-x (arXiv:math/0111013); S. Sachpazis, Primes in arithmetic
progressions under the presence of Landau–Siegel zeroes, J. London Math. Soc. (2) 114 (2026), no. 4,
e70741, https://doi.org/10.1112/jlms.70741, Introduction (quoted from arXiv:2511.16452v2, p. 2); L.
Alpöge, untitled, undated announcement (unrefereed), https://alpo.ge/remark.pdf.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

/--
The negation of `landauSiegelZeroExistence`, as a statement: there are no `D > 0`, primitive
Dirichlet character `χ` modulo `D` with `(χ a).im = 0` for every `a : ZMod D`, and reals `β`, `η`
with `2 ≤ η`, `β = 1 - 1 / (η * log D)`, `β ≠ 1` and `χ.LFunction β = 0`.

Iwaniec (2006, p. 97), on the real exceptional character, writes: "In this article I will tell the
story how the existence or the non-existence of such a character shaped developments in arithmetic",
and: "after powerful researchers made serious attacks on the beast and got painfully defeated, it is
now understandable that these people consider the problem to be as hard as the GRH itself." Conrey
and Soundararajan (2002; arXiv:math/0111013, abstract) "show that for a positive proportion of real
primitive Dirichlet characters chi, the associated Dirichlet L-function L(s,chi) has no zeros on the
positive real axis." Sachpazis (2026, Introduction) writes: "Even though it is widely believed that
Landau-Siegel zeroes are unlikely to exist, their improbable presence can have intriguing
implications." In an untitled, undated announcement (unrefereed), Levent Alpöge writes: "I believe I
have, working with Claude, discovered a proof of the Riemann Hypothesis. In fact, the method easily
extends much further, resolving the so-called Generalized Riemann Hypothesis". He adds: "I decided
to only present Lean."

Source: H. Iwaniec, Conversations on the exceptional character, in Analytic Number Theory (A.
Perelli and C. Viola, eds.), Lecture Notes in Math. 1891, Springer, 2006, 97–132,
https://doi.org/10.1007/978-3-540-36364-4_3, §1; J. B. Conrey and K. Soundararajan, Real zeros of
quadratic Dirichlet L-functions, Invent. Math. 150 (2002), no. 1, 1–44,
https://doi.org/10.1007/s00222-002-0227-x (arXiv:math/0111013); S. Sachpazis, Primes in arithmetic
progressions under the presence of Landau–Siegel zeroes, J. London Math. Soc. (2) 114 (2026), no. 4,
e70741, https://doi.org/10.1112/jlms.70741, Introduction (quoted from arXiv:2511.16452v2, p. 2); L.
Alpöge, untitled, undated announcement (unrefereed), https://alpo.ge/remark.pdf.
-/
public theorem_wanted landauSiegelZeroExistence_refuted : ¬ landauSiegelZeroExistence

end MathlibExt.NumberTheory.SiegelZeroExistenceWanted
