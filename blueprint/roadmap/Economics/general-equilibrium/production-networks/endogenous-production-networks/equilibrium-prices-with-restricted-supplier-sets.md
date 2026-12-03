# Equilibrium prices with restricted supplier sets

Consider an [economy with endogenous choice of suppliers](economy-with-endogenous-choice-of-suppliers.md) in which every industry has a [Cobb–Douglas technology with Hicks-neutral productivity](cobb-douglas-technology-with-hicks-neutral-productivity.md), with exponents $\alpha_{ij}$ and productivities $A_i(S)$. Each industry $i$ may only choose supplier sets from a family $\mathcal S_i$ of subsets of $N$ with $\emptyset \in \mathcal S_i$, for instance sets that exclude its own good. An equilibrium is defined as in the economy, with cost minimization over $S_i \in \mathcal S_i$.

Write $a_i(S) = \log A_i(S)$, $m_i = \log(1 + \mu_i)$ and $\bar\sigma = \max_i \sum_{j \in N} \alpha_{ij} < 1$. The *log price operator* $T : \mathbb{R}^n \to \mathbb{R}^n$ is

$$T_i(p) = m_i + \min_{S \in \mathcal S_i} \Bigl(-a_i(S) + \sum_{j \in S} \alpha_{ij} p_j\Bigr).$$

Order $\mathbb{R}^n$ componentwise, and write $\|\cdot\|_\infty$ for the maximum norm and $\mathbf 1$ for the vector of ones.

**Theorem.**

1. $T$ is monotone, and $\|T(p) - T(q)\|_\infty \le \bar\sigma\, \|p - q\|_\infty$ for all $p, q$.
2. $T$ has exactly one fixed point $p^*$.
3. If $q \in \mathbb{R}^n$ satisfies $T(q) \le q$, then $p^* \le q$.
4. In every equilibrium, the log prices are $p^*$, and each supplier set $S_i$ minimizes $-a_i(S) + \sum_{j \in S} \alpha_{ij} p^*_j$ over $\mathcal S_i$.

**Proof.**

1. Each map $p \mapsto -a_i(S) + \sum_{j \in S} \alpha_{ij} p_j$ is nondecreasing, because $\alpha_{ij} > 0$. It changes by at most

    $$\sum_{j \in S} \alpha_{ij} \|p - q\|_\infty \le \bar\sigma \|p - q\|_\infty$$

    between $p$ and $q$. A minimum of finitely many such maps keeps both properties.

2. *Uniqueness.* If $p$ and $q$ are fixed points, then

    $$\|p - q\|_\infty = \|T(p) - T(q)\|_\infty \le \bar\sigma \|p - q\|_\infty,$$

    so $p = q$.

    *Existence.* Fix any $q$, let $r = \|T(q) - q\|_\infty / (1 - \bar\sigma)$, and let $B$ be the box $\{p : q - r\mathbf 1 \le p \le q + r\mathbf 1\}$, a complete lattice under the componentwise order. For $p \in B$, part 1 gives

    $$\|T(p) - q\|_\infty \le \|T(p) - T(q)\|_\infty + \|T(q) - q\|_\infty \le \bar\sigma r + (1 - \bar\sigma) r = r,$$

    so $T$ maps $B$ into itself. Since $T$ is monotone on $B$, it has a fixed point there, the [least fixed point of a monotone map on a complete lattice](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-least-lfp.md).

3. Let $r = \|T(q) - q\|_\infty / (1 - \bar\sigma)$ and $B' = \{p : q - r\mathbf 1 \le p \le q\}$. For $p \in B'$:
    - monotonicity gives $T(p) \le T(q) \le q$;
    - part 1 gives

        $$T(p) \ge T(q) - \bar\sigma r \mathbf 1 \ge q - (1 - \bar\sigma) r \mathbf 1 - \bar\sigma r \mathbf 1 = q - r\mathbf 1.$$

    So $T$ maps the complete lattice $B'$ into itself and has a fixed point in it. By part 2 that fixed point is $p^*$, so $p^* \le q$.

4. In an equilibrium, contestability gives $P_i = (1 + \mu_i) K_i(S_i, A_i(S_i), P)$, and cost minimization makes $S_i$ minimize $K_i(\cdot, P)$ over $\mathcal S_i$. By the [unit cost of a Cobb–Douglas technology](unit-cost-of-a-cobb-douglas-technology.md),

    $$\log K_i(S, A_i(S), P) = -a_i(S) + \sum_{j \in S} \alpha_{ij} \log P_j.$$

    So the log prices $p = \log P$ satisfy $p = T(p)$, hence $p = p^*$ by part 2, and $S_i$ minimizes the stated expression. ∎

With $\mathcal S_i$ the family of all subsets, $T$ is the logarithm of the [price operator of a Cobb–Douglas economy](price-operator-of-a-cobb-douglas-economy.md).

## Depends on

- [Economy with endogenous choice of suppliers](economy-with-endogenous-choice-of-suppliers.md)
- [Cobb–Douglas technology with Hicks-neutral productivity](cobb-douglas-technology-with-hicks-neutral-productivity.md)

## Proof depends on

- [Unit cost of a Cobb–Douglas technology](unit-cost-of-a-cobb-douglas-technology.md)
- [The least fixed point of a monotone map on a complete lattice](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-least-lfp.md)

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Section 2.4, equation (9), p. 42, and Examples 1–3 (economies in which industries cannot use their own output, and the price iteration of Example 3), pp. 44–51.
