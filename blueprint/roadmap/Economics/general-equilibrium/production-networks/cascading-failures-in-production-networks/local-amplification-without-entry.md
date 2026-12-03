# A matrix inequality behind local amplification

**Theorem.** Let $A$ be a nonnegative $N\times N$ matrix whose rows sum to one, and let $a, b, c$ be vectors in $[0,1]^N$ with $c = a + b$ and $I - \operatorname{diag}(\mathbf 1 - c)A$ invertible. Let $B = (I - \operatorname{diag}(\mathbf 1 - c)A)^{-1}$, and assume $e_k^{\top}Ba > 0$ for every $k$. Then for all $i \ne j$,

$$\frac{e_i^{\top}Be_i}{e_i^{\top}Ba} \ge \frac{e_j^{\top}Be_i}{e_j^{\top}Ba},$$

with strict inequality when $a$ is strictly positive.

The source uses this inequality to show that, without entry, a productivity shock raises the shocked industry's sales most in percentage terms.

## Depends on

None.

## Proof depends on

None.

## Proof sketch

A proof must establish the inequality, for instance through the Neumann series of $B$, treating separately the case where $a$ has zero entries.

## Sources

- D. R. Baqaee, "Cascading failures in production networks", *Econometrica* 86(5):1819–1838, 2018, <https://doi.org/10.3982/ECTA15280>: Appendix E (local amplification), Lemma E.2. Locators are to the working-paper version, whose numbering differs from the published article. Page 56.
