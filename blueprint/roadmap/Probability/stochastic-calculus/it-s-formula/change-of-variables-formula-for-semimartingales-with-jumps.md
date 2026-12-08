# Change-of-variables formula for semimartingales with jumps

Let $X$ be a [semimartingale](semimartingales-with-jumps/semimartingale.md) and $F \in C^2(\mathbb R)$. Then, for every $t \ge 0$, almost surely,

$$F(X_t) - F(X_0) = \int_{(0, t]} F'(X_{s-})\, dX_s + \frac12 \int_{(0, t]} F''(X_{s-})\, d[X]^c_s + \sum_{0 < s \le t} \bigl(F(X_s) - F(X_{s-}) - F'(X_{s-})\,\Delta X_s\bigr),$$

with the [stochastic integral](semimartingales-with-jumps/stochastic-integral-against-a-semimartingale.md) against $X$ and the pathwise integral against the continuous part $[X]^c$ of the [quadratic variation](semimartingales-with-jumps/quadratic-covariation-of-semimartingales.md) of $X$.

## Depends on

- [Semimartingale](semimartingales-with-jumps/semimartingale.md): $X$.
- [Stochastic integral against a semimartingale](semimartingales-with-jumps/stochastic-integral-against-a-semimartingale.md): the first integral.
- [Quadratic covariation of semimartingales](semimartingales-with-jumps/quadratic-covariation-of-semimartingales.md): $[X]^c$.

## Proof depends on

No proof is written here yet.

## Sources

- A. Eberle, *Stochastic Analysis*, lecture notes, University of Bonn, version of November 1, 2019, <https://wt.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Andreas_Eberle/StoAn_19/StochasticAnalysis2019.pdf>, Section 6.4, Theorem 6.31 (here in dimension one).
