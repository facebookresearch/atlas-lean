# Iterating principal powers in the logarithm strip

Let $u,v,w\in\mathbb C$. If $-\pi<\operatorname{Im}(\operatorname{Log}(u)v)\le\pi$, then

$$
u^{vw}=(u^v)^w.
$$

For a nonzero complex number $u$, write $u^v=\exp(\operatorname{Log}(u)v)$ with $-\pi<\operatorname{Im}\operatorname{Log}(u)\le\pi$. At zero use $0^0=1$ and $0^v=0$ when $v\ne 0$. In the strip condition take $\operatorname{Log}(0)=0$.

## Sources

- Mathlib, [`Complex.cpow_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Complex.lean#L88-L91 "Complex.cpow_mul").
- Mathlib, [`Complex.cpow_def`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Complex.lean#L37-L38 "Complex.cpow_def") and [`Complex.log`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/Log.lean#L27-L31 "Complex.log") for the conventions. For the zero convention see [`Complex.log_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/Log.lean#L103 "Complex.log_zero").
