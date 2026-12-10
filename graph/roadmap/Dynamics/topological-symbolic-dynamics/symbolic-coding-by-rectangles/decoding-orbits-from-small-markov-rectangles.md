# Decoding orbits from small Markov rectangles

Let $f=f_M$ be the hyperbolic linear automorphism of the torus $\mathbb T^N=\mathbb R^N/\mathbb Z^N$ induced by a matrix $M\in\mathrm{GL}_N(\mathbb Z)$ with no eigenvalue of modulus one. Take an adapted norm, with $\lVert x_s+x_u\rVert=\max(\lVert x_s\rVert,\lVert x_u\rVert)$ for $x_s\in E^s$, $x_u\in E^u$, so that $\mathrm{ch}(M)=\max\{\lVert M|_{E^s}\rVert,\lVert M^{-1}|_{E^u}\rVert\}<1$ on the stable and unstable subspaces $E^s,E^u$, and fix $\epsilon_0>0$ such that the projection $\mathbb R^N\to\mathbb T^N$ is injective on the ball of radius $2\epsilon_0\max\{\lVert M\rVert,\lVert M^{-1}\rVert\}/(1-\mathrm{ch}(M))$. Points $x,y$ at distance at most $\epsilon_0$ have a local product $[x,y]$, the intersection of the local stable manifold of $x$ with the local unstable manifold of $y$.

A *rectangle* is a set $R\subseteq\mathbb T^N$ of diameter at most $\epsilon_0$ with $[x,y]\in R$ for all $x,y\in R$. It is *proper* if it is the closure of its interior. For $x\in R$, write $W^s_R(x)$ and $W^u_R(x)$ for the intersections of $R$ with the local stable and unstable manifolds of $x$. A *Markov partition* is a finite cover $\mathcal R=(R_\alpha)_{\alpha\in\Lambda}$ of $\mathbb T^N$ by proper rectangles such that, for all $\alpha,\beta\in\Lambda$:

- the interiors $\mathring R_\alpha$ and $\mathring R_\beta$ are disjoint if $\alpha\ne\beta$;
- if $x\in\mathring R_\alpha$ and $f(x)\in\mathring R_\beta$, then $f(W^s_{R_\alpha}(x))\subset W^s_{R_\beta}(f(x))$ and $W^u_{R_\beta}(f(x))\subset f(W^u_{R_\alpha}(x))$.

Its incidence matrix $A$ has $A_{\alpha\beta}=1$ if $f(\mathring R_\alpha)\cap\mathring R_\beta\ne\emptyset$ and $A_{\alpha\beta}=0$ otherwise. Let $(X_A,\sigma_A)$ be the associated subshift of finite type. Then:

1. for every $\omega\in X_A$, the intersection $\bigcap_{n\in\mathbb Z}f^{-n}(R_{\omega_n})$ is a single point $\pi(\omega)$;
2. the map $\pi:X_A\to\mathbb T^N$ is continuous and surjective, and $f\circ\pi=\pi\circ\sigma_A$;
3. for every $\sigma_A$-invariant ergodic probability measure $\mu$ with support $X_A$,

    $$\mu\bigl(\{\omega\in X_A:\operatorname{Card}\pi^{-1}(\pi(\omega))>1\}\bigr)=0.$$

## Expansion

Separate realisation of admissible words, the continuity and surjectivity of the decoder, and almost-everywhere uniqueness for a specified shift law. Distinguish this measure statement from a bound on every fibre.

## Depends on

- [The torus as a product of circles](../../ergodic-theory/lax-approximation-theorem/torus.md)
- [The bilateral full shift](../full-shift-and-cellular-automata/full-shift-space.md)
- [The unit shift](../full-shift-and-cellular-automata/unit-shift.md)
- [Finite forbidden patterns, here on the integers](../decision-problems-for-subshifts-of-finite-type/subshifts-of-finite-type-on-groups.md)

## Proof depends on

- [Baire's theorem](../../../Topology/general-topology/baire-category-theorem.md)

## Sources

- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), §12.1, pp. 130–132, for the adapted norm, $\epsilon_0$, the local product and the shadowing lemma (Lemmas 12.1 and 12.2); §12.2, pp. 132–135, for rectangles, Markov partitions, Theorem 12.4 with its proof, and Remark (1). The existence of Markov partitions is Theorem 12.5, in §12.4.
- F. Paulin, [*Introduction aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_SysDynM2.pdf), 2022–23, Theorem 6.38, p. 199, and [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), preliminary 2026–27 notes, Theorem 12.29, p. 359: the same theorem, for rectangles of diameter at most a sufficiently small $\epsilon>0$.
- R. L. Adler, [*Symbolic dynamics and Markov partitions*](https://arxiv.org/pdf/math/9607214v1), arXiv:math/9607214v1: (5.9)–(5.11), pp. 21–22; Theorem 6.5, p. 24; Lemmas 6.7–6.9, pp. 25–26, for the no-diamond criterion and fibre bounds.
