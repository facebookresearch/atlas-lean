# Exactness of two consecutive linear maps

Let $R$ be a semiring and $M,N,P$ left $R$-modules whose additive structures are commutative monoids. Let $f\colon M\to N$ and $g\colon N\to P$ be $R$-linear. The pair is exact at $N$, meaning that for each $y\in N$ one has $g(y)=0$ if and only if $f(x)=y$ for some $x\in M$, precisely when the following submodules of $N$ agree:

$$
\ker g=\operatorname{im} f.
$$

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`LinearMap.exact_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Exact/Basic.lean#L236-L249 "LinearMap.exact_iff") for the equivalence, with [`Function.Exact`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Exact/Basic.lean#L36-L43 "Function.Exact") for the pointwise condition (the additive version).
