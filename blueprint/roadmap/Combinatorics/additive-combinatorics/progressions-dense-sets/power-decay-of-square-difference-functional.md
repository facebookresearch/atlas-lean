# Power decay of the maximal signed functional

There are absolute constants $a_0>0$ and $C_0\ge1$ such that $\mathcal Y(N)\le C_0 N^{-a_0}$ for every integer $N\ge1$. This is an upper bound on the functional itself; no lower bound in terms of density is used.

In the recurrence put $r=1-3\rho/4$ and choose $a_0=\min\{1/4,\sigma_0/2,\log(1/r)/(4\log M_0)\}$, **after** fixing $M_0$ and $\rho$. Then $\theta=M_0^{2a_0}r<1$. Since $2a_0\le1$, the exceptional primes still satisfy $\sum_{B\ne\varnothing}\eta_B q_B^{2a_0}\le1/4$. For $N\ge2$, every child is positive and shorter than $N$, and the ceiling has the favorable sign:

$$
n_B^{-a_0}\le N^{-a_0}M_0^{2a_0}q_B^{2a_0}.
$$

The contribution of all children under strong induction is at most $(1+u_N)\theta C_0N^{-a_0}$. Take $N_*$ large enough to absorb $u_N$ and the error $K N^{-\sigma_0}$ using $\theta<1$ and $a_0<\sigma_0$. Only then enlarge $C_0$ to cover the finitely many $1\le N<N_*$, including $N=1$ and empty prime sets.

This step follows the argument of a 2026 unrefereed preprint.

## Depends on

- [The signed square-difference functional](signed-square-difference-functional.md)

## Proof depends on

- [The weighted recurrence over exceptional prime sets](exceptional-prime-recurrence.md)

## Sources

- OpenAI, [“A power saving for square-difference-free sets”](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-power-saving-for-square-difference-free-sets-September-24-2026/paper.pdf#page=46), September 24, 2026, Theorem 9.2 and (9.13)–(9.15) (p. 46); finite base range and strong induction, (9.16)–(9.17) (p. 47).
- [Ceiling length under a negative power](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/InductionParameters.lean#L13-L29), in the accompanying public formalization.
- [Uniform decay at every positive length](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/UniformInduction.lean#L28-L49), in the accompanying public formalization.
- [Finite initial range](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/UniformBase.lean#L31-L56), in the accompanying public formalization.
