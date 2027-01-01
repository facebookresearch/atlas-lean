# Local categories

A local category is a finite-limit category whose global-sections functor to sets has a right adjoint; in it, arrows can be closed or dense and objects separated, generic or discrete, much as in sheaf theory.

**Definition (Frey).** A category $\mathcal C$ with finite limits, locally small, is a *local category* when its global-sections functor $\Gamma = \mathcal C(1, -)\colon \mathcal C \to \mathbf{Set}$ has a right adjoint $\nabla$. It is *well-pointed local* if moreover $\Gamma$ is faithful. Let $\eta_C\colon C \to \nabla\Gamma C$ be the unit of the adjunction. For arrows and objects of a local category $\mathcal C$:

1. $f\colon B \to A$ is *dense* if $\Gamma f$ is a bijection, and *closed* if the square with sides $f$, $\eta_B$, $\eta_A$ and $\nabla\Gamma f\colon \nabla\Gamma B \to \nabla\Gamma A$ is a pullback;
2. an object $G$ is *separated* if $\eta_G$ is a monomorphism;
3. an object $G$ is *generic* if every object $C$ has a closed arrow $C \to G$;
4. an object $G$ is *discrete* if for every pair of arrows $e\colon D \to C$ and $f\colon D \to G$ with $e$ closed and $\Gamma e$ surjective there is exactly one $g\colon C \to G$ with $g \circ e = f$.

**Definition (Carboni and Rosolini, as recalled by Frey).** A category $\mathcal C$ with finite limits is *weakly locally cartesian closed*, or *w.l.c.c.*, when every presheaf $(\mathcal C/J)(u^* -, b)\colon (\mathcal C/I)^{\mathrm{op}} \to \mathbf{Set}$, for arrows $b\colon B \to J$ and $u\colon J \to I$, is weakly representable: some object $P$ of $\mathcal C/I$ admits a natural transformation from $(\mathcal C/I)(-, P)$ to it whose components are all surjective. Here $u^*\colon \mathcal C/I \to \mathcal C/J$ is pullback along $u$.

## Depends on

- [Category](../../categories-and-functors/category.md)

## Proof depends on

None.

## Sources

- J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl. Algebra 223(5) (2019) 2000–2014, [doi:10.1016/j.jpaa.2018.08.012](https://doi.org/10.1016/j.jpaa.2018.08.012) (not read; unverified); read in [arXiv:1404.6997v2](https://arxiv.org/abs/1404.6997v2), whose numbering and pages are cited: Definitions 3.2 and 3.3, pp. 8–9, and the definition of w.l.c.c. categories before Proposition 3.7, p. 10, which Frey recalls from A. Carboni and G. Rosolini, *Locally cartesian closed exact completions*, J. Pure Appl. Algebra 154 (2000), Remark 3.2 (not read; unverified).
