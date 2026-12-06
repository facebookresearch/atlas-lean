# Delorme–Guichardet theorem: property (T) and property (FH)

A $\sigma$-compact locally compact group $G$ has Kazhdan's property (T) if and only if it has property (FH): every continuous affine isometric action of $G$ on a real Hilbert space has a global fixed point (equivalently $H^1(G, \pi) = 0$ for every orthogonal representation $\pi$).

A topological group $G$ has **property (FH)** if every continuous action of $G$ by affine isometries on a real Hilbert space $\mathcal{H}$ has a fixed point $v_0 \in \mathcal{H}$ (equivalently, every continuous $1$-cocycle $b : G \to \mathcal{H}$ for an orthogonal representation $\pi$ is a coboundary $b(g) = \pi(g)v_0 - v_0$, i.e., $H^1(G, \pi) = 0$, or equivalently every affine isometric action has bounded orbits).

**Theorem (Delorme, 1977; Guichardet, 1972 — Bekka–de la Harpe–Valette, Theorem 2.12.4).** Let $G$ be a $\sigma$-compact locally compact Hausdorff group (for example, any second-countable Lie group or countable discrete group). Then $G$ has Kazhdan's property (T) if and only if $G$ has property (FH).

Specifically:

1. **Delorme's direction:** for *any* locally compact group $G$, property (T) implies property (FH) (Delorme, 1977).
2. **Guichardet's direction:** for any $\sigma$-compact locally compact group $G$, property (FH) implies property (T) (Guichardet, 1972).

**Corollary (Watatani, 1982; Bekka–de la Harpe–Valette, Section 2.3).** Every discrete group with Kazhdan's property (T) has Serre's property (FA) (fixes a vertex in every inversion-free action on a tree), since an action on a tree $T$ induces an affine isometric action on $\ell^2(E^+(T))$ whose bounded orbits force bounded orbits on $T$ and hence a fixed vertex.

**Proof outline.** Given an affine isometric action $\alpha(g)v = \pi(g)v + b(g)$ with $1$-cocycle $b$, the function $\psi(g) = \|b(g)\|^2$ is conditionally of negative type; by Schoenberg's theorem, $g \mapsto e^{-t \psi(g)}$ ($t > 0$) is positive definite and determines a GNS unitary representation $\pi_t$ with almost-invariant vectors as $t \to 0^+$. Property (T) forces $\pi_t$ to have a nonzero invariant vector for small $t > 0$, which forces $\psi$ to be bounded, so $\alpha$ has a bounded orbit and hence a fixed point (the circumcenter of the orbit in $\mathcal{H}$). Conversely, if $G$ lacks property (T) and is $\sigma$-compact, Guichardet constructs an unbounded $1$-cocycle on an infinite direct sum $\bigoplus_{n=1}^\infty \pi_n$ of representations with $(Q_n, 2^{-n})$-invariant vectors and no nonzero invariant vectors.

## Depends on

- [Almost-invariant vectors and Kazhdan's property (T) for locally compact groups](almost-invariant-vectors-and-kazhdan-property-t.md)
- [Group action](../../../permutation-groups/group-actions/group-action.md)

## Proof depends on

- [Almost-invariant vectors and Kazhdan's property (T) for locally compact groups](almost-invariant-vectors-and-kazhdan-property-t.md)

## Sources

- Patrick Delorme, *1-cohomologie des représentations unitaires des groupes de Lie semi-simples et résolubles. Produits tensoriels continus de représentations*, Bulletin de la Société Mathématique de France 105 (1977), 281–336, [DOI 10.24033/bsmf.1853](https://doi.org/10.24033/bsmf.1853).
- Alain Guichardet, *Sur la cohomologie des groupes topologiques, II*, Bulletin des Sciences Mathématiques (2) 96 (1972), 305–332.
- Yasuo Watatani, *Property T of Kazhdan implies property FA of Serre*, Mathematica Japonica 27 (1982), 97–103.
- Bachir Bekka, Pierre de la Harpe, and Alain Valette, *Kazhdan's Property (T)*, New Mathematical Monographs 11, Cambridge University Press, 2008, [DOI 10.1017/CBO9780511542749](https://doi.org/10.1017/CBO9780511542749), Chapter 2 (Section 2.3 and Theorem 2.12.4).
