# Flexible networks amplify gains and mitigate losses

In the [production network with entry and its efficient allocation](production-network-with-entry-and-efficient-allocation.md), write $C(\theta, z)$ for GDP in the efficient allocation with operating set $\theta \in \{0, 1\}^n$ and productivities $z$, and let $\theta^*(z)$ maximize $C(\cdot, z)$ over $\{0, 1\}^n$. Let $C^*(z) = C(\theta^*(z), z)$.

**Theorem.**

1. For all productivity vectors $z$ and $z'$,

    $$C^*(z') - C^*(z) \ge C(\theta^*(z), z') - C(\theta^*(z), z).$$

2. If $C(\theta, \cdot)$ is continuous for every $\theta \in \{0, 1\}^n$, then $C^*$ is continuous.

**Proof.**

1. $\theta^*(z')$ maximizes $C(\cdot, z')$, so $C(\theta^*(z'), z') \ge C(\theta^*(z), z')$. Subtract $C(\theta^*(z), z)$ from both sides.
2. $C^*(z) = \max_{\theta \in \{0, 1\}^n}C(\theta, z)$ is a maximum of finitely many continuous functions of $z$, hence continuous. ∎

Part 2 is proved under the hypothesis that GDP is continuous in $z$ for each fixed operating set; that continuity is not established on these pages, so part 2 covers Proposition 9 only conditionally.

## Depends on

- [Production network with entry and its efficient allocation](production-network-with-entry-and-efficient-allocation.md)

## Proof depends on

None.

## Sources

- M. Taschereau-Dumouchel, "Cascades and fluctuations in an economy with an endogenous production network", *Review of Economic Studies* 93(2):1354–1392, 2026, <https://doi.org/10.1093/restud/rdaf036>: Section 6, Propositions 9 and 11. Pages 1380–1381.
