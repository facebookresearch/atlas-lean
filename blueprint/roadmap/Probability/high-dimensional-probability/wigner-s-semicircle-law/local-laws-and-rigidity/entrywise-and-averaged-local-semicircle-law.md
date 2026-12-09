# Entrywise and averaged local semicircle law

For a generalized Wigner matrix $H$, the resolvent $G(z) = (H - zI)^{-1}$ approaches $m_{\mathrm{sc}}(z) I$ entrywise with error $\sqrt{\operatorname{Im} m_{\mathrm{sc}}(z)/(N\eta)} + (N\eta)^{-1}$ and in normalized trace with optimal error $(N\eta)^{-1}$, uniformly down to $\operatorname{Im} z \ge N^{-1+\gamma}$.

Let $H$ be an $N \times N$ generalized Wigner matrix ($N \ge 2$) with doubly stochastic variance profile $c_1 N^{-1} \le s_{ij} \le C_1 N^{-1}$ and uniform finite moments $\mathbb{E}|\sqrt{N}\, h_{ij}|^p \le C_p$ for all $p \ge 1$. Fix $\gamma \in (0, 1/2)$ and define the spectral domain (contained, for large $N$, in the domain of Erdős–Knowles–Yau–Yin, Theorem 2.3, and Erdős–Yau, Theorem 6.7 with equation (6.29), taken with parameter $\gamma/3$)

$$
\mathbf{S}(\gamma) := \bigl\{z = E + i\eta \in \mathbb{C}_+ : |E| \le 10,\; N^{-1+\gamma} \le \eta \le 10\bigr\}.
$$

Let $G(z) = (H - zI)^{-1}$ and $m_N(z) = N^{-1} \operatorname{tr} G(z)$ be the resolvent and empirical Stieltjes transform, and let $m_{\mathrm{sc}}(z)$ be the Stieltjes transform of the semicircle law. Then uniformly for $z = E + i\eta \in \mathbf{S}(\gamma)$:

1. **Entrywise local semicircle law:**

    $$
    \max_{1 \le i, j \le N} \bigl|G_{ij}(z) - m_{\mathrm{sc}}(z) \delta_{ij}\bigr| \prec \sqrt{\frac{\operatorname{Im} m_{\mathrm{sc}}(z)}{N\eta}} + \frac{1}{N\eta}.
    $$

2. **Averaged local semicircle law:**

    $$
    \bigl|m_N(z) - m_{\mathrm{sc}}(z)\bigr| \prec \frac{1}{N\eta}.
    $$

    Moreover, outside the spectrum ($|E| \ge 2$ and $\kappa = |E| - 2$), the stronger bound $|m_N(z) - m_{\mathrm{sc}}(z)| \prec \frac{1}{N(\kappa + \eta)} + \frac{1}{(N\eta)^2\sqrt{\kappa + \eta}}$ holds whenever $N\eta \sqrt{\kappa + \eta} \ge N^{\gamma}$.

## Depends on

- [Wigner's semicircle law via the Stieltjes transform and Schur complement](../spectral-laws-and-dyson-bm/semicircle-law-via-stieltjes-transform.md)
- [Generalized Wigner matrices and stochastic domination](generalized-wigner-matrix-and-stochastic-domination.md)
- [Resolvent Schur complement formula and Ward identity](resolvent-schur-complement-and-ward-identity.md)

## Proof depends on

- [Wigner's semicircle law via the Stieltjes transform and Schur complement](../spectral-laws-and-dyson-bm/semicircle-law-via-stieltjes-transform.md)
- [Generalized Wigner matrices and stochastic domination](generalized-wigner-matrix-and-stochastic-domination.md)
- [Resolvent Schur complement formula and Ward identity](resolvent-schur-complement-and-ward-identity.md)
- [Stability of the semicircle self-consistent equation](stieltjes-transform-stability-semicircle.md)
- [Large-deviation bounds and fluctuation averaging for resolvent errors](fluctuation-averaging-for-resolvent-quadratic-forms.md)

## Sources

- L. Erdős, H.-T. Yau, and J. Yin, *Rigidity of eigenvalues of generalized Wigner matrices*, Adv. Math. 229 (2012), no. 3, 1435–1515, [DOI](https://doi.org/10.1016/j.aim.2011.12.010), Theorem 2.1.
- L. Erdős, A. Knowles, H.-T. Yau, and J. Yin, *The local semicircle law for a general class of random matrices*, Electron. J. Probab. 18 (2013), no. 59, 1–58, [DOI](https://doi.org/10.1214/EJP.v18-2473), Theorem 2.3.
- L. Erdős and H.-T. Yau, *A Dynamical Approach to Random Matrix Theory*, Courant Lecture Notes in Mathematics 28, American Mathematical Society (2017), [AMS](https://doi.org/10.1090/cln/028).
