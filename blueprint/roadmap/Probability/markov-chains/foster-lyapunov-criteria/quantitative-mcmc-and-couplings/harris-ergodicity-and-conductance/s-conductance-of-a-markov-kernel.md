# s-conductance of a Markov kernel

This page defines the $s$-conductance of a Markov kernel with an invariant probability measure. This variant of conductance ignores subsets of stationary mass at most $s$, so conductance mixing bounds can apply on continuous or unbounded state spaces where tiny corners have vanishing ordinary conductance.

Let $P$ be a Markov transition kernel on $(\mathcal{X}, \mathcal{B})$ with invariant probability measure $\pi$. For measurable sets $A, B \in \mathcal{B}$, write $A^c := \mathcal{X} \setminus A$ for the complement of $A$ and $Q(A, B) := \int_A P(x, B) \, \pi(dx)$. In particular, the ergodic flow out of $A$ is

$$
Q(A, A^c) := \int_A P(x, A^c) \, \pi(dx).
$$

The ordinary conductance of $(P, \pi)$ is $\Phi := \inf \{ Q(A, A^c) / \min(\pi(A), \pi(A^c)) : A \in \mathcal{B}, \; 0 < \pi(A) < 1 \}$.

**Definition.** For a cutoff parameter $s \in [0, 1/2)$, the **$s$-conductance** of $(P, \pi)$ is
$$
\Phi_s := \inf \left\{ \frac{Q(A, A^c)}{\min(\pi(A), \pi(A^c)) - s} : A \in \mathcal{B}, \; s < \pi(A) < 1 - s \right\},
$$
with $\Phi_0$ recovering the ordinary conductance $\Phi$. Because $\pi$ is invariant for $P$, $Q(A, A^c) = \pi(A) - Q(A, A) = Q(A^c, A)$ holds automatically (even without reversibility), so the infimum may be restricted to $s < \pi(A) \le 1/2$ with denominator $\pi(A) - s > 0$.

## Depends on

- [Markov chain construction theorem](../../../construction-of-markov-chains/markov-chain-construction.md)
- [Conductance of a set for a Markov kernel](../../../canonical-paths-and-multicommodity-flow/cheeger-s-inequality-the-easy-direction/conductance.md)

## Proof depends on

- [Markov chain construction theorem](../../../construction-of-markov-chains/markov-chain-construction.md)
- [Conductance of a set for a Markov kernel](../../../canonical-paths-and-multicommodity-flow/cheeger-s-inequality-the-easy-direction/conductance.md)

## Sources

- L. Lovász and M. Simonovits, *Random walks in a convex body and an improved volume algorithm*, Random Structures & Algorithms 4(4) (1993), 359–412, §1, [DOI:10.1002/rsa.3240040402](https://doi.org/10.1002/rsa.3240040402).
