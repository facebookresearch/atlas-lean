# Global stability parameter

Let $X$ be a measurable space and $H\subseteq\{0,1\}^X$. For a probability measure $D$ on $X\times\{0,1\}$ write $e_D(h)=D\{(x,y):h(x)\ne y\}$ for the error of a binary hypothesis $h$ and $e_D^*=\inf_{h\in H}e_D(h)$, with $\inf\varnothing=+\infty$. Call $D$ realizable if $e_D^*=0$.

The **global stability parameter** $\rho(H)$ is the supremum of the levels $\eta\in[0,+\infty]$ satisfying the following condition. For each $\varepsilon\in(0,+\infty]$ there are a nonnegative integer $n$ and a deterministic learning rule $A$ on $n$ labelled examples such that for every realizable $D$ there is a binary hypothesis $h_D$ on $X$, not necessarily in $H$, with

$$
e_D(h_D)\le\varepsilon\qquad\text{and}\qquad D^n\{S:A(S)=h_D\}\ge\eta.
$$

Thus the same hypothesis must meet the error and frequency bounds. The sample has product law $D^n$, with the empty sample for $n=0$. Measures of arbitrary sets mean outer measures. On a countable $X$ with measurable singletons all these sets are measurable. If there is no realizable distribution, the condition on $D$ is vacuous and $\rho(H)=+\infty$.

## Sources

- `library/CSLibExt/MachineLearning/PACLearning/GlobalStability.lean`, `globalStabilityParameter` and the implementation notes: the weak error bound, extended levels and the vacuous case.
- Z. Chase, S. Moran and A. Yehudayoff, [*Replicability and Stability in Learning*](https://arxiv.org/pdf/2304.03757v2), arXiv:2304.03757v2 (2023), §2.1, the accuracy condition before Definition 2 and Definition 2, pp. 3–4 (not read; unverified): the countable-domain version with labels $\pm1$, strict error bound and supremum over $[0,1]$. [FOCS 2023 edition, *Stability and Replicability in Learning*](https://doi.org/10.1109/FOCS57990.2023.00148) (not read; unverified).
