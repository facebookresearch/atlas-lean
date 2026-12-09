# Discriminatory and sigmoidal activation functions

A function $\sigma : \mathbb{R} \to \mathbb{R}$ is discriminatory on the unit cube $I_n = [0,1]^n$ if the only finite signed regular Borel measure annihilating all ridge functions $x \mapsto \sigma(y^\top x + \theta)$ is the zero measure.

Let $n \ge 1$ be an integer, let $I_n = [0, 1]^n$ be the $n$-dimensional unit cube, and let $M(I_n)$ denote the space of finite signed regular Borel measures on $I_n$.

A function $\sigma : \mathbb{R} \to \mathbb{R}$ is **sigmoidal** if it satisfies the two asymptotic limits

$$
\lim_{t \to +\infty} \sigma(t) = 1, \qquad \lim_{t \to -\infty} \sigma(t) = 0.
$$

A function $\sigma : \mathbb{R} \to \mathbb{R}$ is **discriminatory** on $I_n$ if, for every measure $\mu \in M(I_n)$ for which the integrals exist, the vanishing condition

$$
\int_{I_n} \sigma(y^\top x + \theta)\, d\mu(x) = 0 \quad \text{for all } y \in \mathbb{R}^n \text{ and } \theta \in \mathbb{R}
$$

implies $\mu = 0$.

For any $\sigma : \mathbb{R} \to \mathbb{R}$, the linear space of finite single-hidden-layer superpositions on $I_n$ consists of all functions $G : I_n \to \mathbb{R}$ of the form

$$
G(x) = \sum_{j=1}^{N} \alpha_j \sigma(y_j^\top x + \theta_j),
$$

with $N \ge 1$, $\alpha_j, \theta_j \in \mathbb{R}$, and $y_j \in \mathbb{R}^n$.

## Depends on

None.

## Proof depends on

None.

## Sources

- G. Cybenko, *Approximation by superpositions of a sigmoidal function*, Mathematics of Control, Signals, and Systems 2(4) (1989), 303–314, Section 2 (definitions of sigmoidal and discriminatory functions). <https://doi.org/10.1007/BF02551274>
