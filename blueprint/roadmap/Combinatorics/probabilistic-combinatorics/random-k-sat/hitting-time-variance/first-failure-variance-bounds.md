# Variance bounds for the first unsatisfiable random k-SAT prefix

Fix an integer $k\ge3$. For every $n\ge k$, sample an independent stream of uniform proper $k$-clauses on $n$ variables: the variables in a clause are distinct, their signs are independent and fair, and whole clauses may repeat. Let $H_n$ be the first unsatisfiable prefix length, represented by zero if there is no such prefix. Let $T_{n,B}$ be the same length clipped at $\lfloor Bn\rfloor$ before conversion to the reals, so it equals the cap on an infinite-survival stream. All variances are real variances under the product law.

Write $\ell_3(n)=\log(en)$, $\ell_k(n)=1$ for $k\ge4$, and $U_k=\log 2/[-\log(1-2^{-k})]$. There is a constant $C_k\ge0$ and, for each fixed $B>0$, a constant $C_{k,B}\ge0$ such that for every $n\ge k$,

$$
\operatorname{Var}(H_n)\le C_k n\ell_k(n),\qquad
\operatorname{Var}(T_{n,B})\le C_{k,B}n\ell_k(n).
$$

One constant $c_k>0$ works in both lower bounds. For all sufficiently large $n\ge k$, $\operatorname{Var}(H_n)\ge c_kn$. For every fixed $B>U_k$, $\operatorname{Var}(T_{n,B})\ge c_kn$ for all sufficiently large $n\ge k$; the onset may depend on $B$, but $c_k$ does not. For $k\ge4$ the bounds give linear order; at $k=3$ the upper estimate has a logarithm and the lower estimate does not.

## Proof idea

The cap comparison transfers the upper bound at $U_k$ to $H_n$. In the other direction, start with a lower bound at the single cap $B_0$, transfer it to $H_n$, and then to each cap $B>U_k$. The additive comparison error depends only on $k$ and can be absorbed into a linear lower bound for large $n$.

## Depends on

- [Proper-clause streams, survival and first failure](../proper-clause-stream-and-survival.md)

## Proof depends on

- [Upper variance bound for a clipped first failure](clipped-variance-upper-bound.md)
- [Comparing first failure with a cap at the first-moment density](first-moment-cap-comparison.md)
- [Linear variance at one fixed clipping level](fixed-cap-linear-variance.md)

## Sources

- OpenAI, [model and comparator statement `OAI.RandomKSAT.variance_main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SATVariance.lean#L29-L64), [proof of that statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/SATVariance/Main.lean#L15-L25), and [comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SATVariance.json).
- OpenAI, [uncapped upper bound](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/SATVariance/CapBridge.lean#L175-L187) and [common lower constant](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/SATVariance/LinearLower.lean#L53-L76).
- OpenAI, [scope of the formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/235.md#L11-L15) and [*Variance of the Random k-SAT Hitting Time*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Variance-of-the-Random-k-SAT-Hitting-Time-September-27-2026/article.pdf), Theorem 1.1.
- Background: Ehud Friedgut, [*Sharp thresholds of graph properties, and the k-sat problem*](https://doi.org/10.1090/S0894-0347-99-00305-7), Journal of the American Mathematical Society 12 (1999), 1017–1054.
