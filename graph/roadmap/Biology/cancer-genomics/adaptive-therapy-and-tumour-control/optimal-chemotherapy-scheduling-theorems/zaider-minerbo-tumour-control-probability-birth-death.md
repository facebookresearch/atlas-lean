# Zaider-Minerbo theorem on tumour control probability for arbitrary temporal radiation protocols

For clonogens following a birth–death process with radiation-induced death, the tumour control probability has an exact closed form valid for any temporal dose protocol, reducing to the Poisson formula only in limiting cases.

Let $n_0 \ge 1$ clonogens evolve independently as a linear birth–death process with constant birth rate $b > 0$ and death rate $d + h(t)$, where $d \ge 0$ and $h \ge 0$ is the locally integrable radiation-induced kill rate, and let $S(t) = \exp\left( -\int_0^t h(s)\,ds \right)$ be the radiation surviving fraction. The tumour control probability $\mathrm{TCP}(t)$ is the probability that no clonogen is alive at time $t$.

**Theorem (Zaider–Minerbo 2000).** Under the hypotheses above, for every $t \ge 0$

$$
\mathrm{TCP}(t) = \left[ 1 - \frac{S(t)e^{(b-d)t}}{1 + b\,S(t)e^{(b-d)t}\int_0^t \frac{ds}{S(s)e^{(b-d)s}}} \right]^{n_0} .
$$

This follows from Kendall's extinction formula for time-inhomogeneous birth–death processes; when $b\,S(t)e^{(b-d)t}\int_0^t ds/(S(s)e^{(b-d)s}) \ll 1$ and the expected survivors $n_0S(t)e^{(b-d)t}$ are small, it approaches the Poisson approximation $\exp(-n_0S(t)e^{(b-d)t})$.

## Depends on

None.

## Proof depends on

- [Kendall's law of the linear birth–death process](../../../../Probability/branching-processes/linear-birth-death-process/prob.md)
- [Kendall's extinction probability for the birth–death process](../../../../Probability/branching-processes/linear-birth-death-process/extinction-prob.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Birth–death model of clonogens with time-dependent radiation-induced death
2. Kendall's generating-function solution for time-inhomogeneous birth–death processes
3. Exact TCP formula and comparison with the Poisson approximation

## Sources

- [M. Zaider and G. N. Minerbo, *Tumour control probability: a formulation applicable to any temporal protocol of dose delivery*, Phys. Med. Biol. 45 (2000), 279-293](https://doi.org/10.1088/0031-9155/45/2/303)
