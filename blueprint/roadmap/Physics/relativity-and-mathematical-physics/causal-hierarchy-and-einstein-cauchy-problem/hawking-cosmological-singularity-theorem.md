# Hawking's cosmological singularity theorem

A spacetime obeying the timelike convergence condition that contains a compact spacelike hypersurface with uniformly negative future expansion $\theta \le -c < 0$ is future timelike geodesically incomplete, with an explicit proper-time upper bound.

Let $(M, g)$ be a connected smooth time-oriented Lorentzian manifold of dimension $n \ge 2$ and signature $(-, +, \dots, +)$. Let $\Sigma \subset M$ be a smooth spacelike hypersurface without boundary with future-directed unit normal field $u$. The future expansion of $\Sigma$ is $\theta = \operatorname{tr}_{\bar g} k = \nabla_a u^a$, where $k(X, Y) = g(\nabla_X u, Y)$ is the second fundamental form of $\Sigma$ (so $\theta < 0$ means future-converging, and $\theta > 0$ means future-expanding).

**Theorem (Hawking 1967).** Assume that:

1. **Timelike convergence condition:** $\operatorname{Ric}(v, v) \ge 0$ for every timelike tangent vector $v$ on $M$.
2. **Uniform contraction:** $\Sigma$ is either (a) a compact achronal spacelike hypersurface without boundary, or (b) a smooth spacelike Cauchy hypersurface of $M$, and there exists a constant $c > 0$ such that

$$
\theta(p) \le -c < 0 \qquad \text{for all } p \in \Sigma.
$$

Then:

- In case (a) (compact achronal spacelike $\Sigma$, without assuming $\Sigma$ is Cauchy), $(M, g)$ is future timelike geodesically incomplete: every future-directed timelike curve remaining inside the future Cauchy development $D^+(\Sigma)$ has proper length at most $(n - 1)/c$, and at least one future-inextendible timelike geodesic normal to $\Sigma$ is incomplete.
- In case (b) ($\Sigma$ a smooth spacelike Cauchy hypersurface), every future-directed timelike curve starting on $\Sigma$ has proper length at most $(n - 1)/c$, so every future-directed timelike geodesic orthogonal to $\Sigma$ is future incomplete with length at most $(n - 1)/c$.

By time-reversal ($u \mapsto -u$, $\theta \mapsto -\theta$), if $\theta(p) \ge c > 0$ everywhere on a compact or Cauchy spacelike slice $\Sigma$ (a uniformly expanding universe), then $(M, g)$ is past timelike geodesically incomplete with proper-time bound $(n - 1)/c$.

## Depends on

- [Timelike Raychaudhuri equation and focal-point bound](timelike-raychaudhuri-equation-and-conjugate-points.md)
- [Cauchy hypersurfaces](../lorentzian-geometry-and-causal-structure/is-cauchy-hypersurface.md)

## Proof depends on

- [Timelike Raychaudhuri equation and focal-point bound](timelike-raychaudhuri-equation-and-conjugate-points.md)
- [Geroch–Bernal–Sánchez smooth orthogonal splitting theorem](geroch-bernal-sanchez-splitting-theorem.md)

## Sources

- S. W. Hawking, "The occurrence of singularities in cosmology. III. Causality and singularities", *Proceedings of the Royal Society of London A* 300 (1967), 187–201. https://doi.org/10.1098/rspa.1967.0164, Theorem 1 (cosmological timelike geodesic incompleteness).
- B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity*, Pure and Applied Mathematics 103, Academic Press, 1983 (ISBN 978-0-12-526740-3)., Chapter 14, Theorem 14.55A and Theorem 14.55B (Hawking's singularity theorem for compact and Cauchy slices).
- R. M. Wald, *General Relativity*, University of Chicago Press, 1984. https://doi.org/10.7208/chicago/9780226870373.001.0001, Chapter 9, §9.5, Theorem 9.5.1 (Hawking's cosmological incompleteness theorem).
