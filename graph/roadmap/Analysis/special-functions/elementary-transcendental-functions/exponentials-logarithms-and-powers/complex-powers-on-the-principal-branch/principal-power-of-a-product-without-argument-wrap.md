# Principal power of a product when the arguments add without wrapping

Let $a,b\in\mathbb C$ satisfy $-\pi<\arg a+\arg b\le\pi$. Then for every complex exponent $s$,

$$
(ab)^s=a^s b^s.
$$

For nonzero $z$, take $\arg z\in(-\pi,\pi]$ and $z^s=\exp(s(\log|z|+i\arg z))$. Set $\arg 0=0$, $0^0=1$ and $0^s=0$ for $s\ne0$.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Complex.mul_cpow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Complex.lean#L191-L200 "Complex.mul_cpow").
- Same revision, [principal complex powers at zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Complex.lean#L24-L38) and [principal argument](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/Arg.lean#L150-L158).
