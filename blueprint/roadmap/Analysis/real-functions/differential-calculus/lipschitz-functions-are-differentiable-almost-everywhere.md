# Lipschitz functions are differentiable almost everywhere

Let $E$ and $F$ be finite-dimensional real normed spaces, let $\mu$ be an additive Haar measure on $E$ (for $E = \mathbb{R}$, Lebesgue measure), let $s \subseteq E$, and let $f : E \to F$ be Lipschitz on $s$. Then for $\mu$-almost every $x \in s$, $f$ is differentiable within $s$ at $x$. This is Rademacher's theorem.

## Proof sketch

A function Lipschitz on $s$ extends to a function Lipschitz on all of $E$ (coordinatewise, by the McShane extension for real-valued functions), and composing with a linear isomorphism $F \cong \mathbb{R}^m$ reduces to real-valued functions. A Lipschitz real-valued function has directional derivatives almost everywhere in each direction of a countable dense set, by differentiability almost everywhere of Lipschitz functions of one variable along lines and Fubini's theorem; these combine, by the Lipschitz bound and density, into a derivative almost everywhere.

## Sources

- Mathlib, [LipschitzOnWith.ae_differentiableWithinAt_of_mem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Rademacher.lean#L362 "LipschitzOnWith.ae_differentiableWithinAt_of_mem"), module `Mathlib.Analysis.Calculus.Rademacher`, at the pinned Mathlib commit.
