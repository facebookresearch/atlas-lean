# Composition of induced maps between quotient modules

For $i=1,2,3$, let $R_i$ be a ring with identity, $M_i$ a left $R_i$-module and $N_i$ a submodule of $M_i$. Let $\sigma\colon R_1\to R_2$ and $\tau\colon R_2\to R_3$ be unital ring homomorphisms. Suppose $f\colon M_1\to M_2$ and $g\colon M_2\to M_3$ are additive with $f(rx)=\sigma(r)f(x)$ and $g(sy)=\tau(s)g(y)$ for all $r\in R_1$, $x\in M_1$, $s\in R_2$ and $y\in M_2$.

Assume $f(N_1)\subseteq N_2$ and $g(N_2)\subseteq N_3$. Writing a bar for the [induced map between quotients](induced-map-quotient-modules.md), we have

$$
\overline{g\circ f}=\bar g\circ\bar f\colon M_1/N_1\longrightarrow M_3/N_3
$$

as semilinear maps over $\tau\circ\sigma$.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Submodule.mapQ_comp](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Quotient/Basic.lean#L189-L195) and [RingHomCompTriple](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/CompTypeclasses.lean#L64-L67) for the scalar homomorphism of the composite.
