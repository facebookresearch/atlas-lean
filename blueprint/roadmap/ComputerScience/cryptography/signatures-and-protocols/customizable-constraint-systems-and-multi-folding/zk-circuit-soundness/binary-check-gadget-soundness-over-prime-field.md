# Soundness of the quadratic binary-check gadget over an integral domain

Over any prime field $\mathbb{F}_p$ (and more generally any integral domain $R$), the single quadratic constraint $x(x - 1) = 0$ is both complete and sound for the Boolean predicate $x \in \{0, 1\}$.

Let $R$ be an integral domain (a commutative ring with $1 \neq 0$ and no nonzero zero divisors; in particular, any prime field $\mathbb{F}_p$ or finite field $\mathbb{F}_q$). Consider the single-variable constraint system $\mathcal{C}_{\mathrm{bool}}$ over $R$ consisting of the quadratic equation

$$
x(x - 1) = 0.
$$

**Theorem.** For every $x \in R$, $x(x - 1) = 0$ holds in $R$ if and only if $x \in \{0, 1\}$. Consequently, $\mathcal{C}_{\mathrm{bool}}$ is both complete and sound for the Booleanity relation $S_{\mathrm{bool}} = \{0, 1\} \subseteq R$.

## Proof sketch

Completeness is immediate: substituting $x = 0$ gives $0 \cdot (-1) = 0$ and substituting $x = 1$ gives $1 \cdot 0 = 0$ in any ring. For soundness, suppose $x(x - 1) = 0$ in $R$. Because $R$ is an integral domain, a product of two elements vanishes only if at least one factor vanishes, so either $x = 0$ or $x - 1 = 0$, i.e., $x \in \{0, 1\}$.

## Depends on

- [Completeness, soundness, and determinism of ZK arithmetic circuits](circuit-completeness-soundness-determinism.md)

## Proof depends on

- [Completeness, soundness, and determinism of ZK arithmetic circuits](circuit-completeness-soundness-determinism.md)

## Sources

- J. Thaler, *Proofs, Arguments, and Zero-Knowledge*, Foundations and Trends in Privacy and Security 4(2–4), Now Publishers, 2022, Section 6.2 ([DOI 10.1561/3300000030](https://doi.org/10.1561/3300000030)).
- S. Pailoor et al., "Automated Detection of Under-Constrained Circuits in Zero-Knowledge Proofs", *Proc. ACM Program. Lang.* 7 (PLDI), Article 168, 2023, Section 2 ([DOI 10.1145/3591282](https://doi.org/10.1145/3591282)).
