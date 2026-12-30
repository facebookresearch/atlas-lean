# Nonuniqueness of bounded measurable scalar conductivities in three dimensions, as a statement

Let $\Omega \subset \mathbb R^3$ be a bounded domain with connected complement. For a measurable conductivity $\sigma : \Omega \to (0,\infty)$ bounded away from zero and infinity and boundary values $\varphi \in H^{1/2}(\partial\Omega)$, let $u \in H^1(\Omega)$ be the unique solution of $\nabla\cdot\sigma\nabla u = 0$ in $\Omega$ with $u = \varphi$ on $\partial\Omega$; the Dirichlet-to-Neumann map is $\Lambda_\sigma : \varphi \mapsto \sigma\,\partial u/\partial\nu|_{\partial\Omega}$, with values in $H^{-1/2}(\partial\Omega)$, where $\nu$ is the unit outer normal.

The statement that there exist such a domain $\Omega$ and two such conductivities $\sigma_0 \ne \sigma_1$ with $\Lambda_{\sigma_0} = \Lambda_{\sigma_1}$, so that in dimension three the Dirichlet-to-Neumann map does not determine a bounded measurable conductivity. The page assumes, for this statement, that two conductivities are the same when they agree almost everywhere.

## Remarks

**The source's version.** K. Astala and L. Päivärinta (2006), Annals of Mathematics 163, 265–299, Abstract: in a two-dimensional domain, the bounded measurable conductivity $\sigma$ is recovered uniquely from the Dirichlet to Neumann map of the equation $\nabla\cdot\sigma\nabla u = 0$, while the question stays open in higher dimensions.

The source leaves implicit that two conductivities are the same when they agree almost everywhere.

OpenAI, "Nonuniqueness for Bounded Measurable Scalar Conductivities in Three Dimensions" (September 23, 2026), Theorem 1.1. The source is an unrefereed preprint.

## Expansion

An expansion separates the statement's prerequisites, in the setting of Astala and Päivärinta's Section 1: the Sobolev space $H^1(\Omega)$, the trace space $H^{1/2}(\partial\Omega)$ and its dual $H^{-1/2}(\partial\Omega)$; unique solvability in $H^1(\Omega)$ of $\nabla\cdot\sigma\nabla u=0$ with $u=\varphi$ on $\partial\Omega$ for a measurable $\sigma$ bounded away from zero and infinity; and the Dirichlet-to-Neumann map $\Lambda_\sigma$, with $\sigma\,\partial u/\partial\nu\in H^{-1/2}(\partial\Omega)$ defined by $\langle\sigma\,\partial u/\partial\nu,\psi\rangle=\int_\Omega\sigma\nabla u\cdot\nabla\psi\,dm$ for $\psi\in H^1(\Omega)$ (their (1.3)).

## Sources

- K. Astala and L. Päivärinta, "Calderón's inverse conductivity problem in the plane", Annals of Mathematics 163 (2006), no. 1, 265–299, Abstract and Section 1, <https://annals.math.princeton.edu/2006/163-1/p05>.
- OpenAI, "Nonuniqueness for Bounded Measurable Scalar Conductivities in Three Dimensions" (preprint, unrefereed), September 23, 2026, Theorem 1.1, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Nonuniqueness-for-Bounded-Measurable-Scalar-Conductivities-in-Three-Dimensions-September-23-2026/paper.pdf>.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
