# Ehrhart volume upper bound for centered convex bodies, as a statement

This is the statement that the following holds. Let $n>0$ and let $K$ be a convex compact subset of $\mathbb R^n$ with nonempty interior. If its barycenter, the Lebesgue set average of the identity on $K$, is zero and $\operatorname{int}(K)\cap\mathbb Z^n=\{0\}$, that is, if $K$ is a [lattice-centered body](is-lattice-centered-body.md), then its normalized volume $V(K)$, the real Lebesgue volume with the unit cube of volume one, satisfies

$$V(K)\le \frac{(n+1)^n}{n!}.$$

Only interior lattice points are excluded; boundary lattice points are not. The statement is for general convex bodies with these properties, not just lattice polytopes. It has been claimed as Theorem 1.1 of Chapter 8 of OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science* (p. 220; version of 6 August 2026), for full-dimensional compact convex bodies with barycenter $0$ whose only interior lattice point is $0$, with ordinary Euclidean volume. The source is a preprint; no published version is listed.

Ehrhart posed the bound as a conjecture in 1964, as Nill and Paffenholz record in *On the equality case in Ehrhart's volume conjecture* (Adv. Geom. 14 (2014)). Their Conjecture 1.1 states it, with equality exactly for the convex bodies unimodularly equivalent to $(n+1)\Delta_n$, where $\Delta_n=\operatorname{conv}\{0,e_1,\dots,e_n\}$. Among the cases then proved, they record dimension $2$ and simplices, by Ehrhart, and the convex bodies with barycenter $0$ contained in the dual polytope of a lattice polytope (their Theorem 1.4, which generalizes a corollary of Berman and Berndtsson). Campos, van Hintum, Morris and Tiba (Int. Math. Res. Not. IMRN 2024; arXiv version of 22 June 2022) recall it as the conjecture Ehrhart made in 1964 and give $e^{-\Omega(\sqrt d)}\cdot 4^d$, due to Huang, Slomka, Tkocz and Vritsiou, as the best known upper bound in dimension $d$, and deduce an "almost-exponential improvement" of it (their Theorem 1.4).

## Depends on

- [Lattice-centered body](is-lattice-centered-body.md)

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 8, "The Sharp Inequality in Ehrhart's Volume Conjecture" (version of 6 August 2026; a preprint): Theorem 1.1, p. 220.
- B. Nill and A. Paffenholz, [*On the equality case in Ehrhart's volume conjecture*](https://doi.org/10.1515/advgeom-2014-0001), *Adv. Geom.* 14 (2014), 579–586, §1: Conjecture 1.1 and Theorem 1.4 (read in the authors' copy, [arXiv:1205.1270v2](https://arxiv.org/abs/1205.1270v2)).
- M. Campos, P. van Hintum, R. Morris and M. Tiba, [*Towards Hadwiger's conjecture via Bourgain slicing*](https://doi.org/10.1093/imrn/rnad198), *Int. Math. Res. Not. IMRN* 2024, no. 10, 8282–8295, §1 (read in the authors' copy, [arXiv:2206.11227v1](https://arxiv.org/abs/2206.11227v1), 22 June 2022).
- [Claimed statement: `ehrhart_volume_inequality_for_sets`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/F_EhrhartVolumeInequality.lean#L65-L73)
