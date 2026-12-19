# Nonuniqueness of bounded measurable scalar conductivities in three dimensions, as a statement

Let $\Omega \subset \mathbb R^3$ be a bounded domain with connected complement. For a measurable conductivity $\sigma : \Omega \to (0,\infty)$ bounded away from zero and infinity and boundary values $\varphi \in H^{1/2}(\partial\Omega)$, let $u \in H^1(\Omega)$ be the unique solution of $\nabla\cdot\sigma\nabla u = 0$ in $\Omega$ with $u = \varphi$ on $\partial\Omega$; the Dirichlet-to-Neumann map is $\Lambda_\sigma : \varphi \mapsto \sigma\,\partial u/\partial\nu|_{\partial\Omega}$, with values in $H^{-1/2}(\partial\Omega)$, where $\nu$ is the unit outer normal.

The statement that there exist such a domain $\Omega$ and two such conductivities $\sigma_0 \ne \sigma_1$ with $\Lambda_{\sigma_0} = \Lambda_{\sigma_1}$, so that in dimension three the Dirichlet-to-Neumann map does not determine a bounded measurable conductivity. The page assumes, for this statement, that two conductivities are the same when they agree almost everywhere.

## Remarks

**The source's version.** K. Astala and L. Päivärinta (2006), Annals of Mathematics 163, 265–299, Abstract: in a two-dimensional domain, the bounded measurable conductivity $\sigma$ is recovered uniquely from the Dirichlet to Neumann map of the equation $\nabla\cdot\sigma\nabla u = 0$, while the question stays open in higher dimensions.

The source leaves implicit that two conductivities are the same when they agree almost everywhere.

OpenAI, "Nonuniqueness for Bounded Measurable Scalar Conductivities in Three Dimensions" (September 23, 2026), Theorem 1.1. The source is an unrefereed preprint.

## Depends on

- [Sobolev boundary trace space as a quotient](sobolev-boundary-trace-quotient.md)
- [Unique solvability of the scalar conductivity Dirichlet problem](scalar-conductivity-dirichlet-well-posedness.md)
- [Weak Dirichlet-to-Neumann map for scalar conductivities](weak-scalar-conductivity-dirichlet-to-neumann-map.md)

## Expansion


The Sobolev trace quotient specifies the boundary data, unique solvability gives the interior potential, and the weak flux pairing defines the Dirichlet-to-Neumann map with values in the continuous dual of the trace space. The remaining expansion is to give the three-dimensional construction on a common domain, verify the conductivity bounds and show that the two coefficients differ on a set of positive measure, and prove equality of the maps on the entire trace space.

## Sources

- K. Astala and L. Päivärinta, "Calderón's inverse conductivity problem in the plane", Annals of Mathematics 163 (2006), no. 1, 265–299, Abstract and Section 1, <https://annals.math.princeton.edu/2006/163-1/p05>.
- OpenAI, "Nonuniqueness for Bounded Measurable Scalar Conductivities in Three Dimensions" (preprint, unrefereed), September 23, 2026, Theorem 1.1, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Nonuniqueness-for-Bounded-Measurable-Scalar-Conductivities-in-Three-Dimensions-September-23-2026/paper.pdf>.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
