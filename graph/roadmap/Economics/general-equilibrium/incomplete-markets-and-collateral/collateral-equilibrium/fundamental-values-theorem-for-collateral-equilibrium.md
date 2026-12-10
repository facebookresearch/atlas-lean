# Fundamental values theorem for collateral equilibrium

Consider a collateral equilibrium of an [economy with collateralized securities](economy-with-collateralized-securities.md) in which every consumer's plan is financially interior, with the [fundamental, collateral and liquidity values](fundamental-collateral-and-liquidity-values.md) defined there.

**Theorem.**

1. To every consumer, fundamental values never exceed prices: $FV^i_{0k} \le p_{0k}$ and $FV^i_{(A^j, c^j)} \le q_j$ for all $i$, $k$, $j$.
2. If consumer $i$ sells security $j$, then the liquidity value of $j$ to $i$ is nonnegative, and equals the collateral value to $i$ of the whole collateral bundle:

    $$q_j - FV^i_{(A^j, c^j)} = p_0 \cdot c^j - FV^i_{0c^j} \ge 0.$$

    Every other security with the same collateral has an equal or smaller liquidity value to $i$.

3. Exactly one of the following holds:
    - (i) all collateral and liquidity values of goods held and of securities are zero, and the equilibrium is a [GEI equilibrium](walrasian-and-gei-equilibrium-with-durable-goods.md) of the economy whose securities pay $D^j_s(p) = \operatorname{Del}((A^j, c^j), s, p)$;
    - (ii) fundamental value pricing fails and the equilibrium is not a GEI equilibrium of that economy: there are a consumer $i$, a security $j$ and a commodity $0k$ with $\varphi^i_j = 0$, $LV^i_{(A^j, c^j)} > 0$, $c^j_{0k} > 0$ and $CV^i_{0k} > 0$.

## Depends on

- [Economy with collateralized securities](economy-with-collateralized-securities.md)
- [Fundamental, collateral and liquidity values](fundamental-collateral-and-liquidity-values.md)
- [Walrasian and GEI equilibrium with durable goods](walrasian-and-gei-equilibrium-with-durable-goods.md)

## Proof depends on

- [Pricing of traded collateralized securities](pricing-of-traded-collateralized-securities.md)

## Proof sketch

A proof must write out:

- the marginal argument for part 1: consuming less of a non-collateral good and buying more of any good or security;
- part 2, from part 2 of [pricing of traded collateralized securities](pricing-of-traded-collateralized-securities.md) and part 1;
- for part 3, that the collateral-equilibrium conditions imply the GEI budget and market conditions, and that with quasi-concave utilities the GEI optimality conditions are equivalent to the fundamental pricing equations.;
- the case analysis showing that any failure is of type (ii), including securities that are not traded;
- why types (i) and (ii) are mutually exclusive.

## Sources

- J. Geanakoplos and W. R. Zame, "Collateral equilibrium, I: a basic framework", *Economic Theory* 56:443–492, 2014, <https://doi.org/10.1007/s00199-013-0797-4>: Section 4, the fundamental GEI pricing equations (1)–(3), Theorem 2 (fundamental values) and its proof, pp. 458–461.
