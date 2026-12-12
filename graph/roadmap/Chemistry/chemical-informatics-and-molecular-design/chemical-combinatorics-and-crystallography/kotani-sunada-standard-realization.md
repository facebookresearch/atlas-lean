# Kotani-Sunada Standard Realization Theorem for Crystal Nets

Every crystal net has a periodic placement in Euclidean space, its standard realization, that is harmonic and minimizes energy at unit covolume; it is unique up to motions and realizes every lattice-compatible net symmetry as an isometry.

Let $X_0$ be a finite connected graph (loops and multiple edges allowed) and let $\omega\colon X\to X_0$ be a regular covering whose covering transformation group $L$ is free abelian of rank $d\geq1$, with $X$ connected; such $X$ is a $d$-dimensional crystal lattice. A periodic realization is a map $\Phi$ from the vertices of $X$ to $\mathbb{R}^d$ together with an injective homomorphism $\rho\colon L\to\mathbb{R}^d$ whose image is a lattice, such that $\Phi(\sigma x)=\Phi(x)+\rho(\sigma)$ for all vertices $x$ and all $\sigma\in L$; edges are drawn as segments. It is harmonic if for every vertex $x$

$$
\sum_{e\in E_x}\bigl(\Phi(t(e))-\Phi(x)\bigr)=0,
$$

where $E_x$ is the set of oriented edges with origin $x$ and $t(e)$ is the terminus of $e$. Its energy per period is $E(\Phi)=\frac{1}{2}\sum_{e}|\Phi(t(e))-\Phi(o(e))|^2$, the sum running over lifts of the oriented edges of $X_0$, and $\operatorname{vol}(\rho)$ is the covolume of $\rho(L)$.

**Theorem.** (i) Among all periodic realizations with $\operatorname{vol}(\rho)=1$, the energy $E$ attains its minimum, and every minimizer is harmonic. (ii) Minimizers, called standard realizations, are unique up to Euclidean motions of $\mathbb{R}^d$; without the volume normalization they are unique up to similarity. (iii) A harmonic realization is standard if and only if there is $c>0$ with $\sum_{e}\langle v(e),u\rangle v(e)=c\,u$ for all $u\in\mathbb{R}^d$, where $v(e)=\Phi(t(e))-\Phi(o(e))$ and the sum runs over lifts of the oriented edges of $X_0$. (iv) If $\Phi$ is standard and $g$ is a graph automorphism of $X$ normalizing $L$, there is a Euclidean motion $\tilde g$ of $\mathbb{R}^d$ with $\Phi\circ g=\tilde g\circ\Phi$.

## Context

The standard realization gives a canonical geometric embedding of a chemical net, used to place atoms of framework materials in their most symmetric equilibrium positions and to compare topologies independently of measured coordinates.

## Depends on

None.

## Proof depends on

None.

## Expansion

For fixed $\rho$, harmonic realizations exist and are unique up to translation by the discrete Dirichlet principle on the finite quotient graph, since the graph Laplacian of $X_0$ is invertible on mean-zero functions. Varying $\rho$, the minimal energy is a quadratic form on $\mathrm{Hom}(L,\mathbb{R}^d)$ expressed through the orthogonal projection of edge space onto the harmonic one-forms of $X_0$ restricted to the subspace dual to $L$; minimizing it at fixed covolume reduces to the AM-GM inequality on eigenvalues, whose equality case gives the isotropy condition (iii) and uniqueness up to similarity. Symmetry follows because a graph automorphism normalizing $L$ preserves the energy functional and the volume, so it maps standard realizations to standard realizations, and uniqueness yields the motion $\tilde g$. Prerequisites are the homology of graphs, harmonic one-forms and the discrete Hodge decomposition on $X_0$, and the quadratic-form minimization lemma.

## Sources

- [M. Kotani, T. Sunada, Standard realizations of crystal lattices via harmonic maps, Transactions of the American Mathematical Society 353 (2001) 1-20](https://doi.org/10.1090/S0002-9947-00-02632-5)
