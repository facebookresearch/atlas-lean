# A common free-energy corner for a bounded radial potential on a density interval, as a statement

Let $M(L)$ be the largest number of points in $[0,L]^3$ with pairwise distances at least $1$. This is the statement that there exist a positive packing-density limit $p=\lim_{L\to\infty}M(L)/L^3$, one bounded continuous radial pair potential $\phi:[0,\infty)\to\mathbb R$, and constants $B,C>0$ so that $E_N(x)=\sum_{i<j}\phi(|x_i-x_j|)\ge-BN$ for every configuration and $|\phi(r)|\le C r^{-3-1/32}$ for $r\ge1$, and, with $Z(L,N,\beta)=N!^{-1}\int_{([0,L]^3)^N}e^{-\beta E_N(x)}\,dx$ for $N=\lfloor\rho L^3\rfloor$, there are $\eta>0$ with $I=(5p/3-\eta,5p/3+\eta)\subset(0,\infty)$ and one $\beta_c\in[7/8,9/8]$ such that the limit of $-\log Z/(\beta L^3)$ exists as a finite real $f(\beta,\rho)$ for every $\rho\in I$ and $\beta>0$, and at every $\rho\in I$ the left and right derivatives in $\beta$ at $\beta_c$ exist as finite reals, the right derivative is strictly less than the left derivative, and $f(\cdot,\rho)$ is not differentiable there.

**Conventions.** Use the unit-separated packing limit and canonical configurational integral with natural floor for the particle count, no momentum factor, and a factorial correction.

He, Jauslin, Lebowitz and Peled (2026, abstract) proved a phase transition, in dimension $d>1$, for a continuum particle system whose pair potential contains a modified attractive Kac potential built on a partition of space into cubes, and wrote: "Previous results on phase transitions in continuum systems with stable potentials required the use of unphysical four-body interactions or special symmetries between the liquid and vapor." The statement here concerns one bounded continuous radial pair potential with an algebraic tail. A proof of the statement here has been claimed in an OpenAI preprint, "A radial continuum phase transition with algebraic decay" (24 September 2026).

## Depends on

- [Canonical radial Gibbs weight in a finite box](canonical-radial-weight.md)

## Expansion

- Add pages, each with its source (the OpenAI preprint cited below), for: the stable family and its thermodynamic functions (Section 2); occupation bounds and perturbation estimates (Section 3); ideal attraction and supporting slopes (Section 4); the uniform quantitative range estimate (Section 5); the initial triple of pressure slopes (Section 6); the multiscale potential and the canonical singularity (Section 7).

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.RadialTransition.densityInterval` in the challenge file [lean/ComparatorChallenges/RadialDensityInterval.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/RadialDensityInterval.lean#L57-L67), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/RadialDensityInterval.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/228.md)
- Q. He, I. Jauslin, J. Lebowitz and R. Peled, *Liquid–vapor transition in a model of a continuum particle system with finite-range modified Kac pair potential*, Communications in Mathematical Physics 407 (2026), no. 11, 240, <https://doi.org/10.1007/s00220-026-05735-w>: abstract; read in the arXiv version, <https://arxiv.org/abs/2510.24825v1>.
- OpenAI, *A radial continuum phase transition with algebraic decay* (24 September 2026, released in the openai/math repository), Theorem 1.1, [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-radial-continuum-phase-transition-with-algebraic-decay-September-24-2026/paper.pdf). The source is a preprint; no published version is listed.
