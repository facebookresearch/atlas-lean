# The reciprocal Gamma function is entire

Let $\Gamma$ denote the complex Gamma function. Then $s\mapsto 1/\Gamma(s)$ is complex differentiable at every $s\in\mathbb C$. At $s=0,-1,-2,\ldots$, this reciprocal has value zero: Mathlib sets $\Gamma$ to zero there and uses $0^{-1}=0$, in agreement with the holomorphic extension of the reciprocal from the complement of those points.

## Sources

- Mathlib, [`Complex.differentiable_one_div_Gamma`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Gamma/Beta.lean#L543 "Complex.differentiable_one_div_Gamma").
- Philippe Flajolet and Robert Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf), 1st ed., Cambridge University Press, 2009, §B.3, p. 746, text preceding Eq. (15).
