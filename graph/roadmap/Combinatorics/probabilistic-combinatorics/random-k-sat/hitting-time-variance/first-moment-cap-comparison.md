# Comparing first failure with a cap at the first-moment density

The following is claimed in the openai/math formal development (revision 3344da59) and its manuscript "Variance of the Random k-SAT Hitting Time" (a preprint; no published version is listed).

Let $n\ge k\ge1$ be integers and put $q_k=1-2^{-k}$ and $U_k=\log 2/(-\log q_k)$. In the independent uniform proper-clause model, let $H_n$ be the first unsatisfiable prefix length as a real number (zero at infinity). For a real $B\ge U_k$, let $T_{n,B}$ be that length clipped at $\lfloor Bn\rfloor$ before conversion to the reals.

There is a bound on the mean squared clipping error independent of both $B$ and $n$:

$$
\mathbb E[(H_n-T_{n,B})^2]\le K_k,\qquad
K_k=q_k^{-2}\sum_{j=0}^{\infty}j^2q_k^j.
$$

In particular the variances can be compared in either direction: for $(X,Y)=(H_n,T_{n,B})$ or $(T_{n,B},H_n)$ one has $\operatorname{Var}(X)\le2\operatorname{Var}(Y)+2K_k$.

## Depends on

- [Proper-clause streams, survival and first failure](../proper-clause-stream-and-survival.md)

## Proof depends on

- [First-moment tail for the first unsatisfiable prefix](first-moment-survival-tail.md)

## Sources

- OpenAI, [the geometric clipping error, floor estimate and `cap_error_uniform`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/SATVariance/CapBridge.lean#L66-L132), and [the two variance comparisons](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/SATVariance/CapBridge.lean#L134-L173).
- OpenAI, [*Variance of the Random k-SAT Hitting Time*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Variance-of-the-Random-k-SAT-Hitting-Time-September-27-2026/article.pdf), §5.1, especially equations (5.8)–(5.9). The source is a preprint; no published version is listed.
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
