# Homogeneous monic arch-polynomial condition

For a nonnegative integer $N$ and $g\in\mathbb R[X]$, set
$C=\cos(\pi/8)$, $c=\cos(3\pi/8)$, $u(X)=X^2(1-X^2)$ and

$$
Q(X)=(X-C)^{2N+1}(X-c)^N g(X).
$$

The condition on $g$ is that it be monic of degree $N$ and that there exist
real polynomials $P,J,E$ with $\deg P,\deg J\le N$ and $\deg E<N$ such that

$$
Q(X)=P(u(X))+X J(u(X))+X^2 E(u(X)).
$$

Here the zero polynomial has degree $-\infty$ in the bounds on $P,J,E$;
in particular $E=0$ is allowed when $N=0$.

## Depends on

- No additional graph prerequisites.

## Sources

- [Homogeneous polynomial, harmonic coordinate, and monic condition](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/StripMass/Basic.lean#L76-L89)
- [Verification of the named Lean solution](../../../../../sources/critical-honeycomb-strip-evidence.md)
