# Derivative of a fixed complex power of a function

Let $f:\mathbb C\to\mathbb C$ have complex derivative $d$ at $x\in\mathbb C$, and let $c\in\mathbb C$. Suppose $f(x)$ is outside the nonpositive real axis. Then $z\mapsto f(z)^c$ has complex derivative

$$
c f(x)^{c-1}d
$$

at $x$. For $u,v\in\mathbb C$ with $u\ne0$, write $u^v=\exp(\operatorname{Log}(u)v)$ with $-\pi<\operatorname{Im}\operatorname{Log}(u)\le\pi$. At zero use $0^0=1$ and $0^v=0$ when $v\ne 0$.

## Sources

- Mathlib, [`HasDerivAt.cpow_const`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Deriv.lean#L209-L211 "HasDerivAt.cpow_const").
- Mathlib, [`Complex.cpow_def`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Complex.lean#L37-L38 "Complex.cpow_def") and [`Complex.log`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/Log.lean#L27-L31 "Complex.log") for the conventions. See also [`Complex.slitPlane`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Basic.lean#L626 "Complex.slitPlane") for the domain.
