# Adding exponents of a principal power

For $u,v,w\in\mathbb C$ with $u\ne 0$,

$$
u^{v+w}=u^v u^w.
$$

For a nonzero complex number $u$, write $u^v=\exp(\operatorname{Log}(u)v)$ with $-\pi<\operatorname{Im}\operatorname{Log}(u)\le\pi$.

## Sources

- Mathlib, [`Complex.cpow_add`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Complex.lean#L84-L86 "Complex.cpow_add").
- Mathlib, [`Complex.cpow_def`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Complex.lean#L37-L38 "Complex.cpow_def") and [`Complex.log`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/Log.lean#L27-L31 "Complex.log") for the conventions.
