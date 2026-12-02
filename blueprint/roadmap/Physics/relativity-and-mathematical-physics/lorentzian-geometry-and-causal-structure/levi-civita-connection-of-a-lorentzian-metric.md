# Levi-Civita connection of a Lorentzian metric

**Theorem.** A Lorentzian metric has exactly one torsion-free covariant derivative on the tangent bundle that is compatible with the metric.

Let $(M, g)$ be a smooth manifold with a Lorentzian metric, as on [spacetime](spacetime.md). There is a unique covariant derivative $\nabla$ on $TM$ such that, for all smooth vector fields $X, Y, Z$ on $M$,

1. $\nabla$ is torsion-free: $\nabla_X Y - \nabla_Y X = [X, Y]$, that is, its [The pointwise torsion tensor](../../../Geometry/riemannian-geometry/covariant-derivatives-and-affine-connections/torsion-of-a-tangent-connection/torsion-tensor.md) vanishes;
2. $\nabla$ is compatible with $g$: $X\, g(Y, Z) = g(\nabla_X Y, Z) + g(Y, \nabla_X Z)$.

It is the Levi-Civita connection of $g$. In a chart, $\nabla_{\partial_i} \partial_j = \Gamma^k_{ij} \partial_k$ with $\Gamma^k_{ij} = \tfrac12 g^{km} (\partial_i g_{jm} + \partial_j g_{im} - \partial_m g_{ij})$.

## Depends on

- [Spacetime](spacetime.md)
- [The pointwise torsion tensor](../../../Geometry/riemannian-geometry/covariant-derivatives-and-affine-connections/torsion-of-a-tangent-connection/torsion-tensor.md)

## Proof depends on

None.

## Remarks

The proof is the Koszul formula, $2 g(\nabla_X Y, Z) = X g(Y, Z) + Y g(X, Z) - Z g(X, Y) - g(X, [Y, Z]) - g(Y, [X, Z]) + g(Z, [X, Y])$: its right side determines $\nabla_X Y$ because $g$ is nondegenerate, and conversely defines a connection with both properties. The argument uses only the nondegeneracy of $g$, so it is the one behind the [Riemannian Levi-Civita theorem](../../../Geometry/riemannian-geometry/levi-civita-connection/levi-civita-exists-unique.md).

## Sources

- G. J. Galloway, "Notes on Lorentzian causality", lecture notes, ESI-EMS-IAMP Summer School on Mathematical Relativity, Vienna, 2014, Subsection 1.3 (a Lorentzian manifold, like any pseudo-Riemannian manifold, admits a unique covariant derivative with properties (1)–(5), symmetric and metric; Christoffel symbols in eq. (1.7)). https://www.math.miami.edu/~galloway/vienna-course-notes.pdf
