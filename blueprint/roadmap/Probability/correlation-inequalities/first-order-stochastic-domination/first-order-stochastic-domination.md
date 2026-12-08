# First-order stochastic domination

Let $\alpha$ be a preordered set with a $\sigma$-algebra. A measure $\mu$ on $\alpha$ *stochastically dominates* a
measure $\nu$ on $\alpha$, written $\nu \preceq_{\mathrm{st}} \mu$, if $\nu(U) \le \mu(U)$ for every measurable upper
set $U$ (a set with $x \in U$, $x \le y \Rightarrow y \in U$); the masses are compared in $[0, \infty]$, and neither
measure has to be finite or normalized.

## Remarks

- *The source.* Levin and Peres state: "Suppose now that $\mathcal{X}$ is a set with a partial order $\preceq$. [...] A
  real-valued function $f$ on $\mathcal{X}$ is *increasing* if $f(x) \le f(y)$ whenever $x \preceq y$. For measures
  $\mu$ and $\nu$ on a partially ordered set $\mathcal{X}$, $\nu$ *stochastically dominates* $\mu$, written
  $\mu \preceq \nu$, if $E_\mu(f) \le E_\nu(f)$ for all increasing $f : \mathcal{X} \to \mathbb{R}$." (Section 22.2.2,
  p. 307).
- *How the page differs from the source.* The page compares the masses of measurable upper sets rather than the
  expectations of increasing functions, on a preordered set rather than a partially ordered one, and for arbitrary
  measures, with masses in $[0, \infty]$. It writes $\preceq_{\mathrm{st}}$ for the source's $\preceq$, with the dominated
  measure on the left, as there.

## Sources

- D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*, American Mathematical
  Society, 2nd ed., 2017, <https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf>, Section 22.2.2 (p. 307).
