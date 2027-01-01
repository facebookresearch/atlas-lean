# Euler's reflection formula for the complex Gamma function

Let $\Gamma$ denote the complex Gamma function. For every $s\in\mathbb C$,

$$\Gamma(s)\,\Gamma(1-s)=\frac{\pi}{\sin(\pi s)}.$$

At the integers this is a statement with Mathlib's conventions: $\Gamma$ is set to $0$ at its poles $0,-1,-2,\ldots$, and division by $0$ is $0$. For an integer $s$ one of $s$ and $1-s$ is such a pole, so both sides of the displayed identity are $0$ under these conventions. The formula is the classical reflection identity at every noninteger $s$.

## Sources

- Mathlib, [`Complex.Gamma_mul_Gamma_one_sub`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Gamma/Beta.lean#L398 "Complex.Gamma_mul_Gamma_one_sub").
- Philippe Flajolet and Robert Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf), 1st ed., Cambridge University Press, 2009, §B.3, Eq. (17), p. 746.
  The book states the identity with $\Gamma(-s)$; the recurrence gives the form above at nonintegers.
