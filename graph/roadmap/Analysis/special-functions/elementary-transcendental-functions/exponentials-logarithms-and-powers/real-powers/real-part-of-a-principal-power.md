# Real part of a principal complex power with real exponent

For $z\in\mathbb C$ and $s\in\mathbb R$ the principal power satisfies

$$
\operatorname{Re}(z^s)=|z|^s\cos(s\arg z).
$$

For $z\ne0$ use $\arg z\in(-\pi,\pi]$ and $z^s=\exp(s(\log|z|+i\arg z))$. At zero take $\arg 0=0$, $0^0=1$ and $0^s=0$ for $s\ne0$, including negative $s$.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Complex.cpow_ofReal_re`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Real.lean#L305-L306 "Complex.cpow_ofReal_re").
- Same revision, [principal complex powers at zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Complex.lean#L24-L38) and [principal argument](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/Arg.lean#L150-L158).
- Same revision, [real powers at zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Real.lean#L128-L130).
