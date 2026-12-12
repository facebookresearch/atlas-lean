# Decoding orbits from small Markov rectangles

Let $f=f_M$ be the hyperbolic linear automorphism of the torus $\mathbb T^N=\mathbb R^N/\mathbb Z^N$ induced by a matrix $M\in\mathrm{GL}_N(\mathbb Z)$ with no eigenvalue of modulus one. Let $E^s,E^u$ be the stable and unstable subspaces of $M$, so that $\mathbb R^N=E^s\oplus E^u$. Take a norm adapted to $M$: $\lVert x_s+x_u\rVert=\max(\lVert x_s\rVert,\lVert x_u\rVert)$ for $x_s\in E^s$, $x_u\in E^u$, and $\mathrm{ch}(M)=\max\{\lVert M|_{E^s}\rVert,\lVert M^{-1}|_{E^u}\rVert\}<1$ for the associated operator norm. Fix $\epsilon_0>0$ such that the projection $\mathbb R^N\to\mathbb T^N$ is injective on the ball of radius $2\epsilon_0\max\{\lVert M\rVert,\lVert M^{-1}\rVert\}/(1-\mathrm{ch}(M))$. Benoist and Paulin (§12.1) use the quotient distance on $\mathbb T^N$ induced by this norm: the distance between two points is the infimum of $\lVert v-w\rVert$ over lifts $v,w$ of the respective points. For $x,y$ at distance at most $\epsilon_0$, their local product $[x,y]$ is the unique intersection point of $W^s_{\epsilon_0}(x)$ and $W^u_{\epsilon_0}(y)$, where the local stable manifold $W^s_{\epsilon_0}(x)$ is the set of points $z$ with $f^n(z)$ within distance $\epsilon_0$ of $f^n(x)$ for every $n\ge0$, and the local unstable manifold $W^u_{\epsilon_0}(y)$ is the set of points $z$ with $f^{-n}(z)$ within distance $\epsilon_0$ of $f^{-n}(y)$ for every $n\ge0$.

A *rectangle* is a set $R\subseteq\mathbb T^N$ of diameter at most $\epsilon_0$ with $[x,y]\in R$ for all $x,y\in R$. It is *proper* if it is the closure of its interior. For $x\in R$, its stable and unstable leaves in $R$ are $W^s_R(x)=W^s_{\epsilon_0}(x)\cap R$ and $W^u_R(x)=W^u_{\epsilon_0}(x)\cap R$, respectively (§12.2). A *Markov partition* is a finite cover $\mathcal R=(R_\alpha)_{\alpha\in\Lambda}$ of $\mathbb T^N$ by proper rectangles such that, for all $\alpha,\beta\in\Lambda$:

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

- [Torus](../../ergodic-theory/lax-approximation-theorem/torus.md)
- [Full shift space](../full-shift-and-cellular-automata/full-shift-space.md)
- [Unit shift](../full-shift-and-cellular-automata/unit-shift.md)
- [Subshifts of finite type on a finitely generated group](../decision-problems-for-subshifts-of-finite-type/subshifts-of-finite-type-on-groups.md)

## Proof depends on

- [Baire category theorem for completely pseudometrizable spaces](../../../Topology/general-topology/baire-category-theorem.md)

## Sources

- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), §12.1, pp. 130–132, for the adapted norm, $\epsilon_0$, the local product and the shadowing lemma (Lemmas 12.1 and 12.2); §12.2, pp. 132–135, for rectangles, Markov partitions, Theorem 12.4 with its proof, and Remark (1). The existence of Markov partitions is Theorem 12.5, in §12.4.
- F. Paulin, [*Introduction aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_SysDynM2.pdf), 2022–23, Theorem 6.38, p. 199: the same theorem, for rectangles of diameter at most a sufficiently small $\epsilon>0$.
