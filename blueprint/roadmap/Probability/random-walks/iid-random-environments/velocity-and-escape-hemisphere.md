# Positive-probability transience and the velocity hemisphere, as a statement

Let $d\ge3$. Use the [annealed law from the origin in a fixed independent environment](nearest-neighbor-environment-law.md) with uniform ellipticity as defined there. For a direction $u$ let $A_u=\{\langle X_n,u\rangle\to+\infty\}$. This is the statement that, if $P_\nu(A_\ell)>0$ for any nonzero $\ell$, there exists a nonzero $v$ with $\langle v,\ell\rangle>0$, $P_\nu(X_n/n\to v)=1$, and no other vector with that probability-one limit.

On the unit sphere, the set where $P_\nu(A_u)=1$ equals the set where $P_\nu(A_u)>0$ and both equal $\{u:\|u\|_2=1,\ \langle v,u\rangle>0\}$. Each unit $u$ with $\langle v,u\rangle\le0$ has $P_\nu(A_u)=0$, including the equator.

Drewitz and Ramírez (2014) list as their Open question 2.20: "Let $d \ge 2$. Assume given a RWRE for which (UE) and (IID) are fulfilled, and which is transient in direction $l \in \mathbb{S}^{d-1}$. Is the RWRE necessarily ballistic in direction $l$?" As of 9 December 2026, a proof of the statement here has been claimed in an OpenAI preprint, "Directional transience implies ballisticity" (OpenAI Math Release preprint OAI:Directional-transience-implies-ballisticity-September-23-2026, September 23, 2026, Corollary 1.2). The source is a preprint; no published version is listed.

**Conventions.** Use the annealed path law, uniform ellipticity, and the projection escape events, with no unit-length restriction on the triggering direction $\ell$.

## Depends on

- [IID nearest-neighbor environments and the annealed path law](nearest-neighbor-environment-law.md)

## Proof depends on

- [A directional zero–one law under strict ellipticity](directional-zero-one.md)
- [Almost-sure directional transience implies ballisticity](directional-transience-implies-ballisticity.md)

## Sources

- [Comparator statement: `OAI.DirectionalTransience.positive_probability_transience_velocity_hemisphere`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/VelocityHemisphere.lean#L85-L98), in the formal development in the openai/math repository at commit 3344da59, with its [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/VelocityHemisphere.json).
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/220.md)
- A. Drewitz and A. F. Ramírez, "Selected topics in random walks in random environment", *Topics in Percolative and Disordered Systems*, Springer Proceedings in Mathematics & Statistics 69 (2014), <https://doi.org/10.1007/978-1-4939-0339-9_3>: Open question 2.20; read in [arXiv:1309.2589](https://arxiv.org/abs/1309.2589).
- OpenAI, "Directional transience implies ballisticity", OpenAI Math Release preprint OAI:Directional-transience-implies-ballisticity-September-23-2026, September 23, 2026, Corollary 1.2, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Directional-transience-implies-ballisticity-September-23-2026/paper.pdf>. The source is a preprint; no published version is listed.
