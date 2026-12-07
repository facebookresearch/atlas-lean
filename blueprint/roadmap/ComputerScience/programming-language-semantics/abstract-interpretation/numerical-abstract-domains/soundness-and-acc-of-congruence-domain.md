# Ascending chain condition and soundness of the congruence domain

Granger's congruence lattice satisfies the ascending chain condition so Kleene iteration terminates in finitely many steps without widening, and abstract congruence addition, subtraction, and multiplication are sound (with addition and subtraction exact).

On the [Granger congruence abstract domain](granger-congruence-abstract-domain.md) $\mathcal{G}$, take $\bot$ as absorbing and for nonempty congruences $a_1\mathbb{Z} + b_1$ and $a_2\mathbb{Z} + b_2$ define

$$
(a_1\mathbb{Z} + b_1) +^\sharp (a_2\mathbb{Z} + b_2) = \gcd(a_1, a_2)\,\mathbb{Z} + (b_1 + b_2),
$$

$$
(a_1\mathbb{Z} + b_1) -^\sharp (a_2\mathbb{Z} + b_2) = \gcd(a_1, a_2)\,\mathbb{Z} + (b_1 - b_2),
$$

$$
(a_1\mathbb{Z} + b_1) \times^\sharp (a_2\mathbb{Z} + b_2) = \gcd(a_1 a_2,\, a_1 |b_2|,\, a_2 |b_1|)\,\mathbb{Z} + b_1 b_2.
$$

Then:

1. **Ascending chain condition (no widening needed).** $\mathcal{G}$ (and every finite Cartesian power $\mathcal{G}^V$) satisfies the ascending chain condition, even though $\mathcal{G}$ has infinite height (chains of arbitrary finite length exist starting from $2^k\mathbb{Z}$). Indeed, any strict ascent from $a_1\mathbb{Z} + b_1$ to $a_2\mathbb{Z} + b_2$ with $a_1 > 0$ forces $a_2$ to be a positive proper divisor of $a_1$, so at most $\Omega(a_1)$ further strict steps can occur (where $\Omega(a_1)$ counts prime factors of $a_1$ with multiplicity); from $0\mathbb{Z} + b$, the first strict ascent yields either a positive modulus $a > 0$ or $\top$. By [finite Kleene stabilization under ACC](../../../../Order/fixed-points-domain-theory/lfp-eq-i-sup-iterate-of-well-founded-gt.md), Kleene iteration of any monotone transformer on $\mathcal{G}^V$ reaches its exact least fixed point in finitely many steps.
2. **Soundness and optimality.** Every abstract operation $\mathrm{op}^\sharp \in \{+^\sharp, -^\sharp, \times^\sharp\}$ is sound: $\{x \mathbin{\mathrm{op}} y \mid x \in a_1\mathbb{Z} + b_1,\; y \in a_2\mathbb{Z} + b_2\} \subseteq \gamma_{\mathcal{G}}((a_1\mathbb{Z} + b_1) \mathbin{\mathrm{op}^\sharp} (a_2\mathbb{Z} + b_2))$, with exactness ($=$) for $+^\sharp$ and $-^\sharp$ and optimality ($\alpha_{\mathcal{G}}$ of the concrete product) for $\times^\sharp$.

## Depends on

- [Granger congruence abstract domain](granger-congruence-abstract-domain.md)
- [Kleene iteration reaches the least fixed point under the ascending chain condition](../../../../Order/fixed-points-domain-theory/lfp-eq-i-sup-iterate-of-well-founded-gt.md)

## Proof depends on

- [Granger congruence abstract domain](granger-congruence-abstract-domain.md)
- [Kleene iteration reaches the least fixed point under the ascending chain condition](../../../../Order/fixed-points-domain-theory/lfp-eq-i-sup-iterate-of-well-founded-gt.md)
- [Soundness via abstraction or concretization](../../static-analysis/sound-optimal-and-complete-abstractions/soundness-via-abstraction-or-concretization.md)

## Sources

- P. Granger, "Static analysis of arithmetical congruences", *International Journal of Computer Mathematics* 30(3–4):165–190, 1989, Sections 3–4, <https://doi.org/10.1080/00207168908803778>
- A. Miné, *Tutorial on Static Inference of Numeric Invariants by Abstract Interpretation*, Foundations and Trends in Programming Languages 4(3–4):120–372, 2017, Section 4.3, <https://doi.org/10.1561/2500000034>
