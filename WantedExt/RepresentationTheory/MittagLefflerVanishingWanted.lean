/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Module.LinearMap.Defs
public import MathlibExt.Algebra.Homology.LimOne
public import MathlibExt.Algebra.Homology.LimOneMittagLeffler

/-!
# Mittag-Leffler towers of modules have vanishing first derived limit

The Mittag-Leffler vanishing theorem for inverse systems of modules over a ring, together
with the fact that every inverse system of finite abelian groups is Mittag-Leffler.
-/

@[expose] public section

namespace WantedExt.RepresentationTheory.MittagLefflerVanishing

/-- **Mittag-Leffler towers have vanishing first derived limit.** Let `R` be a ring and
`(B n, d n)` an inverse system (tower) of `R`-modules indexed by `ℕ`. If the tower satisfies
the Mittag-Leffler property — for each `n`, the images of the transition composites
`B (n + k) → B n` are the same for all sufficiently large `k` (`LimOne.IsMittagLeffler` of
the underlying additive maps; as sets these are the submodule images) — then its first
derived limit vanishes: `LimOne.limOne` of the tower (the cokernel of the difference map
`(x n) ↦ (x n - d n (x (n + 1)))`) is trivial. Moreover, every inverse system of finite
abelian groups is Mittag-Leffler (abelian groups viewed as `ℤ`-modules, via
`AddMonoidHom.toIntLinearMap`); in particular, `lim¹` vanishes for every such system.

Sources: J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
electronic edition v2.3, Chapter II, §7, pp. 138–139 (the Mittag-Leffler property) and
Proposition (2.7.4), p. 140; The Stacks Project, Lemma 15.88.1 (3) (Tag 07KW),
https://stacks.math.columbia.edu/tag/07KW, with `R lim` represented by the two-term complex
of item (2) (Homology, Definition 12.31.2, Tag 02N0). -/
public theorem_wanted subsingleton_limOne_of_isMittagLeffler_module
    {R : Type*} [Ring R]
    {B : ℕ → Type*} [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]
    (d : ∀ n, B (n + 1) →ₗ[R] B n) :
    (LimOne.IsMittagLeffler (fun n => (d n).toAddMonoidHom) →
      Subsingleton (LimOne.limOne (fun n => (d n).toAddMonoidHom))) ∧
      ((∀ n, Finite (B n)) → LimOne.IsMittagLeffler (fun n => (d n).toAddMonoidHom))

end WantedExt.RepresentationTheory.MittagLefflerVanishing
