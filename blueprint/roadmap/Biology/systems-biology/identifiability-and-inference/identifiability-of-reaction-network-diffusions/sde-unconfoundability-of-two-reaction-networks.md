# SDE unconfoundability of two reaction networks

This page asks when two reaction networks on the same species can always be told apart from the laws of their diffusion approximations, whatever rate constants they carry. It answers the question through cones of drift and diffusion contributions at each source complex.

**Setting.** A reaction network $\mathcal{N} = (\mathcal{S}, \mathcal{C}, \mathcal{R})$ has species $\mathcal{S}=\{S_1,\dots,S_n\}$, complexes $\mathcal{C}$ (nonnegative integer combinations of species, written as vectors in $\mathbb{Z}^n_{\ge 0}$) and reactions $y\to y'\in\mathcal{R}$. Each reaction consumes its *source complex* $y$ and produces its product complex $y'$. With mass-action rate constants $\kappa=(\kappa_{y\to y'})>0$, the network has diffusion approximation (chemical Langevin SDE)

$$dX_t = \sum_{y\to y'\in\mathcal{R}} \kappa_{y\to y'}X_t^{y}(y'-y)\,dt + \Bigl(\sum_{y\to y'}\kappa_{y\to y'}X_t^{y}(y'-y)(y'-y)^{\top}\Bigr)^{1/2} dW_t ,$$

where $X_t\in\mathbb{R}^n_{>0}$ is the vector of species abundances, $X_t^{y}=\prod_{i=1}^n X_{t,i}^{y_i}$, $W$ is an $n$-dimensional Brownian motion and the square root is the positive semidefinite one. Here $(y'-y)(y'-y)^{\top}$ is the $n\times n$ product of the column vector $y'-y$ with its transpose. Started at $x$ in a bounded open set $U\subseteq\mathbb{R}^n_{>0}$ and stopped on leaving $U$, the solution is unique, so its law is determined by the drift and diffusion matrix. A second network $\mathcal{N}'=(\mathcal{S},\mathcal{C}',\mathcal{R}')$ on the same species carries rate constants $\kappa'>0$. Two networks are *unconfoundable* if no choice of rate constants gives them the same law. For a source complex $y$ of $\mathcal{R}$, the open cone

$$\operatorname{Cone}_{\mathcal{R}}(y) = \Bigl\{\sum_{y\to y'\in\mathcal{R}}\alpha_{y\to y'}\bigl(y'-y,(y'-y)(y'-y)^{\top}\bigr) : \alpha > 0\Bigr\}$$

is the set of positive combinations, with one coefficient $\alpha_{y\to y'}>0$ for each reaction of $\mathcal{R}$ with source $y$. $\operatorname{Cone}_{\mathcal{R}'}(y)$ is defined in the same way from the reactions of $\mathcal{R}'$.

**Theorem.** Let $\mathcal{N}$ and $\mathcal{N}'$ share species, with $\mathcal{R} \ne \mathcal{R}'$. $\mathcal{N}$ and $\mathcal{N}'$ are unconfoundable iff they have different source complexes, or the same source complexes and for **some** source $y$ the open cones $\operatorname{Cone}_{\mathcal{R}}(y)$ and $\operatorname{Cone}_{\mathcal{R}'}(y)$ are disjoint.

## Expansion

The SDE law fixes, for each monomial $x^y$, the sum of $\kappa_{y\to y'}(y'-y)$ (drift) and of $\kappa_{y\to y'}(y'-y)(y'-y)^\top$ (diffusion). Distinct source complexes give linearly independent monomials, so the problem splits by source: two networks can mimic each other iff their positive cones intersect. Matching laws requires, monomial by monomial, a common point of the two cones at every source $y$. The rate constants at different sources can be chosen independently, so confoundability means that the cones meet at every source, and unconfoundability means that they are disjoint at some source.

The criterion is derived from two results of the source rather than transcribed from its Theorem 3.3(2). The source's Theorem 5.4 states that $\mathcal{N}$ and $\mathcal{N}'$ are confoundable w.r.t. their generators iff they have the same source complexes and $\operatorname{Cone}_{\mathcal{R}}(y)\cap\operatorname{Cone}_{\mathcal{R}'}(y)\ne\emptyset$ for every source complex $y$. The source's proof in Section 7 shows that two networks are confoundable w.r.t. their SDEs iff they are confoundable w.r.t. their generators: equal generators on a bounded open set give equal stopped laws by uniqueness of the martingale problem, and equal stopped laws give equal generators. Negating Theorem 5.4 then gives the criterion above, with "some". Theorem 3.3(2) as printed says "for every source complex"; this appears to be a typo, because that version is not the negation of Theorem 5.4. Disjoint cones at every source are sufficient for unconfoundability but not necessary.

Uniqueness of the law itself follows from strong existence and uniqueness up to the exit time of bounded open sets of the positive orthant and the martingale problem for the generator.

## Sources

- L. Faul, L. Hoessly, P. Xia, "Identifiability of SDEs for reaction networks", *European Journal of Applied Mathematics* 37(6) (2026), 1487–1505, Theorem 3.3(2), Theorem 5.4 and Section 7, <https://doi.org/10.1017/s0956792526100382> (preprint arXiv:2505.07638).
