# Linear variance at one fixed clipping level

Fix an integer $k\ge3$ and write $U_k=\log 2/[-\log(1-2^{-k})]$. For $n\ge k$, let $T_{n,B}$ be the first unsatisfiable prefix length of independent uniform proper $k$-clauses on $n$ variables, stopped at $\lfloor Bn\rfloor$ even if all prefixes are satisfiable. There exist one real $B_0\ge U_k$, a constant $c_0>0$, and an integer $N$, depending only on $k$, such that

$$
\operatorname{Var}(T_{n,B_0})\ge c_0 n\qquad(n\ge N,\ n\ge k).
$$

## Proof idea

A clause with a variable unused by all the other clauses cannot change which sublists are satisfiable. Its position can still change the first failure index: inserting it before the first failure delays that index by one. At a suitable fixed density the expected number of clauses with disjoint support from all the others is linear in $n$. Randomizing their positions gives a linear variance contribution. A sparse-prefix satisfiability estimate and the first-moment tail control failures outside the window used for this insertion argument.

## Depends on

- [Proper-clause streams, survival and first failure](../proper-clause-stream-and-survival.md)

## Proof depends on

- [First-moment tail for the first unsatisfiable prefix](first-moment-survival-tail.md)

## Sources

- OpenAI, [private variables and harmless insertion](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/SATVariance/BystanderStops.lean#L56-L76), [the change of index](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/SATVariance/BystanderStops.lean#L117-L123), and [the expected number of isolated supports](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/SATVariance/IsolatedSupports.lean#L119-L125).
- OpenAI, [the finite-list variance bound](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/SATVariance/FailureWindows.lean#L180-L231) and [its transfer to the clipped stopping time, `fixed_cap_variance_lower`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/SATVariance/LinearLower.lean#L13-L51).
