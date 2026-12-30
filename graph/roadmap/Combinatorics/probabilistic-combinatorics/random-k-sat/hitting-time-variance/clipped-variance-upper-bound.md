# Upper variance bound for a clipped first failure

The following is claimed in the openai/math formal development (revision 3344da59) and its manuscript "Variance of the Random k-SAT Hitting Time" (a preprint; no published version is listed).

Fix an integer $k\ge3$ and a real $B>0$. For each integer $n\ge k$, take independent uniform proper $k$-clauses on $n$ variables. Let $T_{n,B}$ be the first unsatisfiable prefix length clipped at $L=\lfloor Bn\rfloor$, with value $L$ if no prefix fails. Put $\ell_3(n)=\log(en)$ and $\ell_k(n)=1$ for $k\ge4$.

There is a constant $C_{k,B}\ge0$ such that for every $n\ge k$,

$$
\operatorname{Var}(T_{n,B})\le C_{k,B}\,n\ell_k(n).
$$

## Depends on

- [Proper-clause streams, survival and first failure](../proper-clause-stream-and-survival.md)

## Proof depends on

- [Second moment of the delay from omitting one clause](clause-omission-second-moment.md)

## Sources

- OpenAI, [`capped_coordinate_omission`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/SATVariance/FiniteVariance.lean#L184-L190) and [`capped_variance_upper`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/SATVariance/CappedUpper.lean#L75-L113).
- OpenAI, [*Variance of the Random k-SAT Hitting Time*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Variance-of-the-Random-k-SAT-Hitting-Time-September-27-2026/article.pdf), Lemma 3.1 and §4.4. The source is a preprint; no published version is listed.
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
