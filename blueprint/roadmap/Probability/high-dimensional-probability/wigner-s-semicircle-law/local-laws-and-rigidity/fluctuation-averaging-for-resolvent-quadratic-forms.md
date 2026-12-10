# Large-deviation bounds and fluctuation averaging for resolvent errors

For a generalized Wigner matrix, each local self-consistent error $Z_i = (1 - \mathbb{E}_i)\sum_{a,b \ne i} h_{ia} G_{ab}^{(i)} h_{bi}$ obeys a quadratic-form large-deviation bound of size $\Phi$, while their weighted average $N^{-1}\sum_{i=1}^N t_i Z_i$ exhibits cancellation down to $\Phi^2$.

Let $H = (h_{ij})_{1 \le i, j \le N}$ be a generalized Wigner matrix ($N \ge 2$) with variance matrix $S = (s_{ij})$ and uniform $p$-th moment bounds $\mathbb{E}|\sqrt{N}\, h_{ij}|^p \le C_p$ for all $p \ge 1$. Fix $z = E + i\eta \in \mathbb{C}_+$ with $|E| \le 10$ and $N^{-1} < \eta \le 10$. For each $1 \le i \le N$, let $\mathbb{E}_i$ denote partial expectation with respect to the $i$-th row and column of $H$, and define the quadratic-form fluctuation

$$
Z_i(z) := (1 - \mathbb{E}_i) \sum_{a, b \ne i} h_{ia} G_{ab}^{(i)}(z) h_{bi} = \sum_{a \ne i} \bigl(|h_{ia}|^2 - s_{ia}\bigr) G_{aa}^{(i)}(z) + \sum_{a \ne b,\; a, b \ne i} h_{ia} G_{ab}^{(i)}(z) h_{bi}.
$$

1. **Large-deviation bounds for independent quadratic forms (Erdős–Knowles–Yau–Yin, Appendix C, Theorem C.1):** For any deterministic $N \times N$ matrix $B = (B_{ab})$ and independent centered random variables $(X_a)_{a=1}^N$ with $\mathbb{E}|X_a|^2 = 1$ and $\mathbb{E}|X_a|^p \le C_p$, one has

    $$
    \left|\sum_{a=1}^N (|X_a|^2 - 1) B_{aa}\right| \prec \left(\sum_{a=1}^N |B_{aa}|^2\right)^{1/2}, \qquad \left|\sum_{a \ne b} \overline{X_a} B_{ab} X_b\right| \prec \left(\sum_{a \ne b} |B_{ab}|^2\right)^{1/2}.
    $$

    On an event where $\Lambda(z) := \max_{k,l} |G_{kl}(z) - \delta_{kl} m_{\mathrm{sc}}(z)| \prec N^{-c}$, this yields $|Z_i(z)| \prec \sqrt{(\operatorname{Im} m_{\mathrm{sc}}(z) + \Lambda(z))/(N\eta)}$ (Erdős–Knowles–Yau–Yin, Section 5, Lemma 5.2).

2. **Fluctuation averaging theorem (Erdős–Knowles–Yau–Yin, Section 4, Theorems 4.6 and 4.7):** Let $\Phi$ be a deterministic control parameter satisfying $N^{-1/2} \le \Phi \le N^{-c}$ for some constant $c > 0$. Suppose that at $z$, the off-diagonal resolvent entries satisfy $\max_{i \ne j} |G_{ij}(z)| \prec \Phi$ and the diagonal entries satisfy $|G_{ii}(z) - m_{\mathrm{sc}}(z)| \prec N^{-c}$. Then for any deterministic bounded weights $(t_i)_{i=1}^N$ with $\max_i |t_i| \le 1$, via $Q_i(1/G_{ii}) = h_{ii} - Z_i$ in Erdős–Knowles–Yau–Yin Theorem 4.7,

    $$
    \left|\frac{1}{N} \sum_{i=1}^N t_i Z_i(z)\right| \prec \Phi^2.
    $$

## Depends on

- [Generalized Wigner matrices and stochastic domination](generalized-wigner-matrix-and-stochastic-domination.md)
- [Resolvent Schur complement formula and Ward identity](resolvent-schur-complement-and-ward-identity.md)

## Proof depends on

- [Generalized Wigner matrices and stochastic domination](generalized-wigner-matrix-and-stochastic-domination.md)
- [Resolvent Schur complement formula and Ward identity](resolvent-schur-complement-and-ward-identity.md)

## Sources

- L. Erdős, A. Knowles, H.-T. Yau, and J. Yin, *The local semicircle law for a general class of random matrices*, Electron. J. Probab. 18 (2013), no. 59, 1–58, [DOI](https://doi.org/10.1214/EJP.v18-2473), Section 4, Theorems 4.6–4.7, Section 5, Lemma 5.2, and Appendix C, Theorem C.1.
- L. Erdős, A. Knowles, and H.-T. Yau, *Averaging fluctuations in resolvents of random band matrices*, Ann. Henri Poincaré 14 (2013), no. 8, 1837–1926, [DOI](https://doi.org/10.1007/s00023-013-0235-y), Section 4, Theorem 4.8 (with special cases Proposition 3.3 and Proposition 6.1).
- L. Erdős and H.-T. Yau, *A Dynamical Approach to Random Matrix Theory*, Courant Lecture Notes in Mathematics 28, American Mathematical Society (2017), [AMS](https://doi.org/10.1090/cln/028).
