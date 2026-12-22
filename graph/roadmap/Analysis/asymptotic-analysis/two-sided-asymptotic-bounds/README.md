# Two-sided asymptotic bounds

For functions $f,g$ on the same filtered domain with normed values, $f=Θ_L(g)$ means both $f=O_L(g)$ and $g=O_L(f)$. Here $L$ is a filter on their common domain, and $u=O_L(v)$ means that some nonnegative real constant $C$ bounds $‖u(x)‖$ by $C‖v(x)‖$ eventually along $L$.

## Idea

This compares sizes up to fixed factors in both directions; it does not require the relative error to vanish.

## Statements

- [Mutual big O bounds](mutual-big-o-bounds.md) (`Asymptotics.IsTheta`)

## In Mathlib

- [`Asymptotics.IsTheta.trans`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Asymptotics/Theta.lean#L61 "Asymptotics.IsTheta.trans") — chaining two-sided comparisons (`Analysis/Asymptotics/Theta`).
- [`Complex.isTheta_ofReal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Asymptotics.lean#L23 "Complex.isTheta_ofReal") — embedding a real-valued function in the complex numbers preserves its order (`Analysis/Complex/Asymptotics`).
