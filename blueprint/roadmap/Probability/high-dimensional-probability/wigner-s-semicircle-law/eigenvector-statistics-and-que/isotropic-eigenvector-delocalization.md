# Isotropic eigenvector delocalization for generalized Wigner matrices

Every normalized eigenvector $\mathbf{u}_k$ of an $N \times N$ generalized Wigner matrix satisfies optimal delocalization $\max_k |\langle \mathbf{q}, \mathbf{u}_k \rangle|^2 \prec N^{-1}$ along any deterministic unit vector $\mathbf{q}$, and in particular $\max_k \|\mathbf{u}_k\|_\infty \le N^{-1/2+\varepsilon}$ with overwhelming probability.

Let $H$ be an $N \times N$ generalized Wigner matrix ($N \ge 2$) with doubly stochastic variance profile $c_1 N^{-1} \le s_{ij} \le C_1 N^{-1}$ and uniform moment bounds $\mathbb{E}|\sqrt{N}\, h_{ij}|^p \le C_p$ for all $p \ge 1$. Let $(\mathbf{u}_1, \dots, \mathbf{u}_N)$ be an orthonormal eigenbasis of $H$ associated with the ordered eigenvalues $\lambda_1 \le \dots \le \lambda_N$. Then:

1. **Isotropic delocalization:** for every deterministic unit vector $\mathbf{q} \in \mathbb{C}^N$ ($\|\mathbf{q}\|_2 = 1$), uniformly in $\mathbf{q}$,

    $$
    \max_{1 \le k \le N} \bigl|\langle \mathbf{q}, \mathbf{u}_k \rangle\bigr|^2 \prec \frac{1}{N}.
    $$

2. **Complete ($\ell^\infty$) delocalization:** taking a union bound over the standard coordinate basis $\mathbf{q} = \mathbf{e}_1, \dots, \mathbf{e}_N$, for every $\varepsilon > 0$ and every $D > 0$ there exists $N_0(\varepsilon, D)$ such that for all $N \ge N_0(\varepsilon, D)$,

    $$
    \mathbb{P}\Bigl(\max_{1 \le k \le N} \|\mathbf{u}_k\|_\infty > N^{-1/2 + \varepsilon}\Bigr) \le N^{-D}.
    $$

## Depends on

- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)

## Proof depends on

- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)
- [Isotropic local semicircle law](../local-laws-and-rigidity/isotropic-local-semicircle-law.md)
- [Strong Bai–Yin theorem, upper bound](../../operator-norm-of-random-matrices/wigner-op-norm-le-two-add.md)

## Sources

- A. Bloemendal, L. Erdős, A. Knowles, H.-T. Yau, and J. Yin, *Isotropic local laws for sample covariance and generalized Wigner matrices*, Electron. J. Probab. 19 (2014), no. 33, 1–53, [DOI](https://doi.org/10.1214/EJP.v19-3054), Section 2.2, Theorem 2.16.
- L. Erdős, B. Schlein, and H.-T. Yau, *Local semicircle law and complete delocalization for Wigner random matrices*, Comm. Math. Phys. 287 (2009), no. 2, 641–655, [DOI](https://doi.org/10.1007/s00220-008-0636-9), Theorem 1.2.
- L. Erdős and H.-T. Yau, *A Dynamical Approach to Random Matrix Theory*, Courant Lecture Notes in Mathematics 28, American Mathematical Society (2017), [AMS](https://doi.org/10.1090/cln/028).
