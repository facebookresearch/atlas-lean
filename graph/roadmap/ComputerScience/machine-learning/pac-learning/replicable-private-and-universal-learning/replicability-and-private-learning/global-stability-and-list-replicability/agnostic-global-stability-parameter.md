# Agnostic global stability parameter

Let $X$ be a measurable space and $H\subseteq\{0,1\}^X$. For a probability measure $D$ on $X\times\{0,1\}$ write $e_D(h)=D\{(x,y):h(x)\ne y\}$ for the error of a binary hypothesis $h$ and $e_D^*=\inf_{h\in H}e_D(h)$, with $\inf\varnothing=+\infty$.

The **agnostic global stability parameter** $\rho_{\mathrm{agn}}(H)$ is the supremum of the levels $\eta\in[0,+\infty]$ such that for each $\varepsilon\in(0,+\infty]$ there are a nonnegative integer $n$ and a deterministic rule $A$ on $n$ labelled examples with the following property. For every $D$, not just those with $e_D^*=0$, there is a binary hypothesis $h_D$ on $X$, not necessarily in $H$, satisfying

$$
e_D(h_D)\le e_D^*+\varepsilon\qquad\text{and}\qquad D^n\{S:A(S)=h_D\}\ge\eta.
$$

The sample has product law $D^n$, with the empty sample for $n=0$. Measures of arbitrary sets mean outer measures. On a countable $X$ with measurable singletons all these sets are measurable. For $H=\varnothing$ the error bound is automatic. If $X=\varnothing$, there is no $D$ and the supremum is $+\infty$.

## Sources

- `library/CSLibExt/MachineLearning/PACLearning/GlobalStability.lean`, `agnosticGlobalStabilityParameter`: the definition with excess error for all distributions.
- Z. Chase, S. Moran and A. Yehudayoff, [*Replicability and Stability in Learning*](https://arxiv.org/pdf/2304.03757v2), arXiv:2304.03757v2 (2023), §2.1, Definition 2, and §3.4, pp. 4 and 9 (not read; unverified): the realizable parameter and the question of agnostic stability, not this definition. [FOCS 2023 edition, *Stability and Replicability in Learning*](https://doi.org/10.1109/FOCS57990.2023.00148) (not read; unverified).
