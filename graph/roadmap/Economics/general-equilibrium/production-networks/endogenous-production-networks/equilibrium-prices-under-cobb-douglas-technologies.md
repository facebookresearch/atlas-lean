# Equilibrium prices under Cobb–Douglas technologies

In an [economy with endogenous choice of suppliers](economy-with-endogenous-choice-of-suppliers.md), let every industry have a [Cobb–Douglas technology with Hicks-neutral productivity](cobb-douglas-technology-with-hicks-neutral-productivity.md), with exponents $\alpha_{ij}$ and productivities $A_i(S_i)$. Fix a network $S = (S_1, \dots, S_n)$ and write:

- $a_i = \log A_i(S_i)$ and $m_i = \log(1 + \mu_i)$;
- $\alpha(S)$ for the $n \times n$ matrix with entries $\alpha_{ij}(S) = \alpha_{ij}$ if $j \in S_i$ and $\alpha_{ij}(S) = 0$ otherwise.

**Theorem.** The matrix $I - \alpha(S)$ is invertible, and its inverse $\mathcal L(S) = (I - \alpha(S))^{-1}$ has nonnegative entries. A price vector $P \in \mathbb{R}^n_{>0}$ satisfies

$$P_i = (1 + \mu_i)\, K_i\bigl(S_i, A_i(S_i), P\bigr) \quad \text{for every } i$$

if and only if its logarithm $p = (\log P_1, \dots, \log P_n)$ is

$$p = -\mathcal L(S)\,(a - m).$$

In particular, exactly one such $P$ exists.

**Proof.** The matrix $\alpha(S)$ has nonnegative entries and row sums $\sum_{j \in S_i} \alpha_{ij} \le \sum_{j \in N} \alpha_{ij} < 1$. So $I - \alpha(S)$ is [invertible](../../leontief-input-output-model/is-unit-one-sub-of-row-sum-lt-one.md), and its inverse is [nonnegative](../../leontief-input-output-model/inv-one-sub-nonneg-of-row-sum-lt-one.md).

For $P \in \mathbb{R}^n_{>0}$, the [unit cost of a Cobb–Douglas technology](unit-cost-of-a-cobb-douglas-technology.md) gives

$$\log\bigl((1 + \mu_i) K_i(S_i, A_i(S_i), P)\bigr) = m_i - a_i + \sum_{j \in S_i} \alpha_{ij} p_j.$$

So the conditions $P_i = (1 + \mu_i) K_i(S_i, A_i(S_i), P)$ for all $i$ are equivalent to $p = m - a + \alpha(S)\, p$, that is, to $(I - \alpha(S))\, p = -(a - m)$. By invertibility, this holds exactly when $p = -\mathcal L(S)(a - m)$. ∎

These prices depend on the technologies and distortions only, not on preferences.

## Depends on

- [Economy with endogenous choice of suppliers](economy-with-endogenous-choice-of-suppliers.md)
- [Cobb–Douglas technology with Hicks-neutral productivity](cobb-douglas-technology-with-hicks-neutral-productivity.md)

## Proof depends on

- [Unit cost of a Cobb–Douglas technology](unit-cost-of-a-cobb-douglas-technology.md)
- [Invertibility of 1 − A when row sums are below one](../../leontief-input-output-model/is-unit-one-sub-of-row-sum-lt-one.md)
- [Leontief inverse is nonnegative when row sums are below one](../../leontief-input-output-model/inv-one-sub-nonneg-of-row-sum-lt-one.md)

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Section 2.4, equations (9) and (10) and the Leontief inverse, p. 42.
