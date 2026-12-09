# Comparing first failure with a cap at the first-moment density

Let $n\ge k\ge1$ be integers and put $q_k=1-2^{-k}$ and $U_k=\log 2/(-\log q_k)$. In the independent uniform proper-clause model, let $H_n$ be the first unsatisfiable prefix length as a real number (zero at infinity). For a real $B\ge U_k$, let $T_{n,B}$ be that length clipped at $\lfloor Bn\rfloor$ before conversion to the reals.

There is a bound on the mean squared clipping error independent of both $B$ and $n$:

$$
\mathbb E[(H_n-T_{n,B})^2]\le K_k,\qquad
K_k=q_k^{-2}\sum_{j=0}^{\infty}j^2q_k^j.
$$

In particular the variances can be compared in either direction: for $(X,Y)=(H_n,T_{n,B})$ or $(T_{n,B},H_n)$ one has $\operatorname{Var}(X)\le2\operatorname{Var}(Y)+2K_k$.

## Proof idea

Summing the geometric bound beyond the cap gives a squared-error estimate proportional to $2^n q_k^{\lfloor Bn\rfloor}$. The floor costs at most a factor $q_k^{-1}$: the remaining factor is $(2q_k^B)^n$, which decays for $B>U_k$ but equals one at $B=U_k$. The uniform comparison needs only boundedness at equality.

## Depends on

- [Proper-clause streams, survival and first failure](../proper-clause-stream-and-survival.md)

## Proof depends on

- [First-moment tail for the first unsatisfiable prefix](first-moment-survival-tail.md)

## Sources

- OpenAI, [the geometric clipping error, floor estimate and `cap_error_uniform`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/SATVariance/CapBridge.lean#L66-L132), and [the two variance comparisons](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/SATVariance/CapBridge.lean#L134-L173).
- OpenAI, [*Variance of the Random k-SAT Hitting Time*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Variance-of-the-Random-k-SAT-Hitting-Time-September-27-2026/article.pdf), §5.1, especially equations (5.8)–(5.9).
