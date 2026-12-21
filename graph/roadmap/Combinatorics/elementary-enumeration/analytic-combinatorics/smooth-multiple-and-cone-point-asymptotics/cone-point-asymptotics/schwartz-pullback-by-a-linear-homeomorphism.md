# Schwartz pullback by a linear homeomorphism

Let $D,E,F$ be real normed spaces. Let $\mathbb K$ be a real or complex scalar field (`RCLike`) over which $F$ is also a normed space. Write $\mathcal S(E,F)$ for the space of smooth $F$-valued maps $f$ with finite seminorms $\sup_{x\in E}\|x\|^a\|D^b f(x)\|$ for all nonnegative integers $a,b$, equipped with the topology these seminorms define. Here $D^b$ denotes the iterated real Fréchet derivative, with $D^0f=f$.

For a continuous real-linear equivalence $g:D\to E$ with continuous inverse, pullback is the continuous $\mathbb K$-linear map

$$
\mathcal S(E,F)\longrightarrow\mathcal S(D,F),\qquad f\longmapsto f\circ g.
$$

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`SchwartzMap.compCLMOfContinuousLinearEquiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/SchwartzSpace/Basic.lean#L1006-L1013 "SchwartzMap.compCLMOfContinuousLinearEquiv").
