# The dilaton equation for $\psi$-class intersection numbers

For all $g, n \ge 0$ with $2g - 2 + n > 0$ and non-negative integers $d_1, \dots, d_n$, inserting a single factor $\psi_{n+1}$ multiplies the intersection number by the negative Euler characteristic $2g - 2 + n$.

Specifically, for every $g, n \ge 0$ with $2g - 2 + n > 0$ and every $(d_1, \dots, d_n) \in \mathbb{Z}_{\ge 0}^n$,

$$\int_{\overline{\mathcal{M}}_{g,n+1}} \psi_1^{d_1} \cdots \psi_n^{d_n} \psi_{n+1} = (2g - 2 + n) \int_{\overline{\mathcal{M}}_{g,n}} \psi_1^{d_1} \cdots \psi_n^{d_n}.$$

More generally, for any class $\alpha \in A^*(\overline{\mathcal{M}}_{g,n}, \mathbb{Q})$ (including any polynomial in $\lambda$-classes),

$$\int_{\overline{\mathcal{M}}_{g,n+1}} \pi^*(\alpha) \, \psi_1^{d_1} \cdots \psi_n^{d_n} \psi_{n+1} = (2g - 2 + n) \int_{\overline{\mathcal{M}}_{g,n}} \alpha \, \psi_1^{d_1} \cdots \psi_n^{d_n}.$$

The proof notes that $\psi_{n+1} \cdot [D_{i,n+1}] = 0$ for every $1 \le i \le n$ (because marking $n+1$ lies on a $3$-pointed $\mathbb{P}^1$ component over $D_{i,n+1}$), so $\psi_1^{d_1} \cdots \psi_n^{d_n} \psi_{n+1} = \pi^*(\psi_1^{d_1} \cdots \psi_n^{d_n}) \psi_{n+1}$, and then pushes forward using $\pi_*(\psi_{n+1}) = \kappa_0 = (2g - 2 + n)[\overline{\mathcal{M}}_{g,n}]$. Note that the stability hypothesis $2g - 2 + n > 0$ excludes $(g, n) = (1, 0)$, where the one-point value $\int_{\overline{\mathcal{M}}_{1,1}} \psi_1 = \frac{1}{24}$ is an independent initial condition.

## Depends on

- [Cotangent line $\psi$-classes on $\overline{\mathcal{M}}_{g,n}$](psi-classes-on-mbar-gn.md)
- [Hodge $\lambda$-classes on $\overline{\mathcal{M}}_{g,n}$](lambda-classes-on-mbar-gn.md)

## Proof depends on

- [Cotangent line $\psi$-classes on $\overline{\mathcal{M}}_{g,n}$](psi-classes-on-mbar-gn.md)
- [Comparison of $\psi$-classes under the forgetful morphism](psi-class-pullback-comparison-lemma.md)
- [Arbarello–Cornalba and Mumford $\kappa$-classes on $\overline{\mathcal{M}}_{g,n}$](kappa-classes-on-mbar-gn.md)
- [Hodge $\lambda$-classes on $\overline{\mathcal{M}}_{g,n}$](lambda-classes-on-mbar-gn.md)

## Sources

- E. Witten, *Two-dimensional gravity and intersection theory on moduli space*, Surveys in Differential Geometry 1 (1991), §2, eq. (2.26), p. 252, [https://doi.org/10.4310/SDG.1990.v1.n1.a5](https://doi.org/10.4310/SDG.1990.v1.n1.a5).
- E. Arbarello, M. Cornalba, and P. A. Griffiths, *Geometry of Algebraic Curves, Volume II*, Springer, 2011, Chapter XVII, §4, eq. (4.31), pp. 575–576, [https://doi.org/10.1007/978-3-540-69392-5](https://doi.org/10.1007/978-3-540-69392-5).
