# Concavity from an antitone derivative

Let $D \subseteq \mathbb R$ be convex and let $f \colon \mathbb R \to \mathbb R$ be continuous on $D$ and differentiable on the interior of $D$, with derivative antitone (nonincreasing) on the interior of $D$. Then $f$ is concave on $D$: $f((1 - s)x + sy) \ge (1 - s)f(x) + s f(y)$ for all $x, y \in D$ and $s \in [0, 1]$.

## Proof sketch

The derivative of $-f$ is monotone on the interior of $D$, so $-f$ is convex on $D$ by the mean value theorem applied to slopes of chords, and $f$ is concave.

## Sources

- [Mathlib, `AntitoneOn.concaveOn_of_deriv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Deriv.lean#L58-L62), module `Mathlib.Analysis.Convex.Deriv`, at the pinned Mathlib commit.
