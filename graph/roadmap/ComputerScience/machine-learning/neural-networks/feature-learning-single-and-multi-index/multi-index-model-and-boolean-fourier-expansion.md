# Multi-index target models and Fourier–Hermite expansions

A multi-index target function $f^*(x) = h(U^\top x)$ depends only on a low-dimensional $P$-coordinate subspace ($P \ll d$) of high-dimensional Boolean or Gaussian inputs, and its spectral structure is encoded by its Fourier–Walsh or multivariate Hermite support.

Let $d \ge P \ge 1$ be integers. A **multi-index model** on $\mathbb{R}^d$ (or the Boolean hypercube $\{\pm 1\}^d$) is a target function $f^* : \mathbb{R}^d \to \mathbb{R}$ of the form

$$
f^*(x) = h\bigl(\langle u_1, x \rangle, \dots, \langle u_P, x \rangle\bigr),
$$

where $U = [u_1, \dots, u_P] \in \mathbb{R}^{d \times P}$ has orthonormal columns ($U^\top U = I_P$) spanning a latent $P$-dimensional **index subspace** and $h : \mathbb{R}^P \to \mathbb{R}$ is a square-integrable link function. Two canonical spectral representations govern feature learning as $d \to \infty$ with fixed $P$:

- **Sparse Boolean hypercube setting:** $x \sim \mathrm{Unif}(\{\pm 1\}^d)$ and $f^*(x) = h(x_{i_1}, \dots, x_{i_P})$ depends on $P$ unknown coordinates, admitting the unique Fourier–Walsh expansion $h(z) = \sum_{S \subseteq [P]} \hat{h}(S) \prod_{j \in S} z_j$ with spectral support $\mathcal{S}(h) = \{S \subseteq [P] : \hat{h}(S) \ne 0\}$.
- **Isotropic Gaussian setting:** $x \sim \mathcal{N}(0, I_d)$ and $h \in L^2(\mathcal{N}(0, I_P))$, admitting the multivariate Hermite expansion $h(z) = \sum_{\alpha \in \mathbb{N}^P} \frac{c_\alpha}{\alpha!} \prod_{j=1}^P h_{\alpha_j}(z_j)$.

## Depends on

- [Single-index regression model and link function](single-index-model-and-link-function.md)
- [Hermite expansion and information exponent of a link function](hermite-expansion-and-information-exponent.md)

## Proof depends on

- [Single-index regression model and link function](single-index-model-and-link-function.md)

## Sources

- E. Abbe, E. Boix-Adserà, and T. Misiakiewicz, *The merged-staircase property: a necessary and nearly sufficient condition for SGD learning of sparse functions on two-layer neural networks*, Proceedings of the 35th Conference on Learning Theory (COLT 2022), PMLR 178, 4782–4887, Section 1 and Section 2. <https://proceedings.mlr.press/v178/abbe22a.html>
- E. Abbe, E. Boix-Adserà, and T. Misiakiewicz, *SGD learning on neural networks: leap complexity and saddle-to-saddle dynamics*, Proceedings of the 36th Conference on Learning Theory (COLT 2023), PMLR 195, 2552–2623, Section 1. <https://proceedings.mlr.press/v195/abbe23a.html>
