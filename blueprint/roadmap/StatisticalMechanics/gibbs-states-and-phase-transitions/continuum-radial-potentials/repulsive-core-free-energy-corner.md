# A common continuum free-energy corner for a divergent-core potential, as a statement

This is the statement that there exist a radial potential $\phi:\mathbb R\to\mathbb R$, a finite real function $f(\beta,\rho)$, a nonempty open interval $I\subset(0,\infty)$, and $\beta_c\in(1/2,3/2)$ with the following properties. The interaction at displacement $x$ is $\phi(|x|)$ for $x\ne0$ and $+\infty$ at collision, and this extended-real interaction is measurable. The potential is bounded above and below on each compact interval of positive radii, tends to $+\infty$ as $r\downarrow0$, and is bounded above by a negative constant on some closed interval $[r_1,r_2]$ with $0<r_1<r_2$. Its tail satisfies $\int_R^\infty r^2|\phi(r)|\,dr<\infty$ for some $R>0$, and $\phi(r)=o(r^{-3})$ as $r\to\infty$. For some $B$ its total pair energy is at least $-BN$ for every $N$-particle configuration.

Let $Z=1$ for zero particles and otherwise $N!^{-1}\int e^{-\beta E_N}$ over the product of centered cubes $[-L/2,L/2]^3$, with Boltzmann weight zero at configurations of energy $+\infty$. For every $\beta,\rho>0$, as $L\to\infty$ with $N=\lfloor\rho L^3\rfloor$, $L^{-3}\log Z\to-\beta f(\beta,\rho)$. For every $\rho\in I$ there are finite left and right derivatives of $f(\cdot,\rho)$ at the same $\beta_c$, with the right derivative strictly smaller.

**Conventions.** Use extended-real stable pair energy and the canonical partition integral, with divergent core, zero collision weight, and factorial and inverse-temperature normalization as stated.

He, Jauslin, Lebowitz and Peled (2026, abstract) proved a phase transition, in dimension $d>1$, for a continuum particle system whose pair potential contains a modified attractive Kac potential built on a partition of space into cubes, and wrote: "Previous results on phase transitions in continuum systems with stable potentials required the use of unphysical four-body interactions or special symmetries between the liquid and vapor." The statement here concerns one radial pair potential with a divergent repulsive core. A proof of the statement here has been claimed in an OpenAI preprint, "A continuum temperature singularity for a radial pair potential" (24 September 2026).

## Depends on

- [Canonical radial Gibbs weight in a finite box](canonical-radial-weight.md)

## Expansion

- Add pages, each with its source (the OpenAI preprint cited below), for: the stable class with four-particle clusters (Section 2); uniform estimates and the Kac approximation (Section 3); the initial triple of supporting slopes (Section 4); persistence under a small attractive perturbation (Section 5); the single potential and its common temperature singularity (Section 6).

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.ContinuumTemperature.main_theorem` in the challenge file [lean/ComparatorChallenges/ContinuumTransition.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ContinuumTransition.lean#L47-L60), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ContinuumTransition.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/228.md)
- Q. He, I. Jauslin, J. Lebowitz and R. Peled, *Liquid–vapor transition in a model of a continuum particle system with finite-range modified Kac pair potential*, Communications in Mathematical Physics 407 (2026), no. 11, 240, <https://doi.org/10.1007/s00220-026-05735-w>: abstract; read in the arXiv version, <https://arxiv.org/abs/2510.24825v1>.
- OpenAI, *A continuum temperature singularity for a radial pair potential* (24 September 2026, released in the openai/math repository), Theorem 1.1, [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-continuum-temperature-singularity-for-a-radial-pair-potential-September-24-2026/paper.pdf). The source is a preprint; no published version is listed.
