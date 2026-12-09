# Reaction identifiability criterion for the SDE

This page asks when the mass-action rate constants of a reaction network can be recovered from the law of its diffusion approximation (the chemical Langevin SDE). It answers the question with a condition on the reaction vectors at each source complex.

**Setting.** A reaction network $\mathcal{N} = (\mathcal{S}, \mathcal{C}, \mathcal{R})$ has species $\mathcal{S}=\{S_1,\dots,S_n\}$, complexes $\mathcal{C}$ (nonnegative integer combinations of species, written as vectors in $\mathbb{Z}^n_{\ge 0}$) and reactions $y\to y'\in\mathcal{R}$. Each reaction consumes its *source complex* $y$ and produces its product complex $y'$. With mass-action rate constants $\kappa=(\kappa_{y\to y'})\in\mathbb{R}^d_{>0}$, where $d$ is the number of reactions, the network has diffusion approximation (chemical Langevin SDE)

$$dX_t = \sum_{y\to y'\in\mathcal{R}} \kappa_{y\to y'}X_t^{y}(y'-y)\,dt + \Bigl(\sum_{y\to y'}\kappa_{y\to y'}X_t^{y}(y'-y)(y'-y)^{\top}\Bigr)^{1/2} dW_t ,$$

where $X_t\in\mathbb{R}^n_{>0}$ is the vector of species abundances, $X_t^{y}=\prod_{i=1}^n X_{t,i}^{y_i}$, $W$ is an $n$-dimensional Brownian motion and the square root is the positive semidefinite one. Here $(y'-y)(y'-y)^{\top}$ is the $n\times n$ product of the column vector $y'-y$ with its transpose. Started at $x$ in a bounded open set $U\subseteq\mathbb{R}^n_{>0}$ and stopped on leaving $U$, the solution is unique, so its law is determined by the drift and diffusion matrix. $\mathcal{N}$ is *reaction-identifiable* w.r.t. its SDE if distinct rate vectors give distinct SDE laws, for every such $U$ and every start $x\in U$.

**Theorem.** $\mathcal{N}$ is reaction-identifiable w.r.t. its SDE iff, for every source complex $y$, the generalized reaction vectors

$$\bigl\{\bigl(y'-y,\ (y'-y)(y'-y)^{\top}\bigr) : y \to y' \in \mathcal{R}\bigr\}$$

are linearly independent.

## Expansion

The SDE law fixes, for each monomial $x^y$, the sum of $\kappa_{y\to y'}(y'-y)$ (drift) and of $\kappa_{y\to y'}(y'-y)(y'-y)^\top$ (diffusion). Distinct source complexes give linearly independent monomials, so the problem splits by source: rates are recoverable iff the combined vectors are independent. The deterministic analogue uses only $y'-y$, which is why the stochastic criterion is weaker. Uniqueness of the law itself follows from strong existence and uniqueness up to the exit time of bounded open sets of the positive orthant and the martingale problem for the generator.

## Sources

- L. Faul, L. Hoessly, P. Xia, "Identifiability of SDEs for reaction networks", *European Journal of Applied Mathematics* 37(6) (2026), 1487–1505, Theorem 3.3(1), <https://doi.org/10.1017/s0956792526100382> (preprint arXiv:2505.07638).
