# Finite-dimensional Stinespring dilation of a quantum channel

Let $A$ and $B$ be nonzero finite-dimensional complex Hilbert spaces. Write $\mathcal L(A)$ for the linear operators on $A$,
and similarly for $B$. Let $\Phi : \mathcal L(A) \to \mathcal L(B)$ be a quantum channel, that is, a completely positive,
trace-preserving linear map.

There are a nonzero finite-dimensional complex Hilbert space $E$ and a linear isometry $V : A \to B \otimes E$ such that

$$
\Phi(X) = \operatorname{Tr}_E(V X V^*) \qquad \text{for every } X \in \mathcal L(A).
$$

Here $V^*$ is the adjoint of $V$, and $\operatorname{Tr}_E$ is the partial trace over the environment $E$.

## Depends on

- [Quantum channel](../../../QuantumInformation/quantum-operations/quantum-channel.md): complete positivity and trace preservation.
- [Partial trace over the second factor](../../../LinearAlgebra/linear-maps-and-duality/partial-trace/partial-trace-right.md): the map $\operatorname{Tr}_E$.

## Proof depends on

- [Finite Kraus representation for complex matrix maps](choi-theorem/exists-kraus.md): a finite Kraus family for $\Phi$.

## Sources

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018, Section 2.2.2, Corollary 2.27, implication 1 ⇒ 5, equation (2.130), p. 89.
