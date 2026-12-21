# Tate algebra and generalized polyradius Gauss norm

For a complete non-Archimedean field $k$ and polyradius $r \in \mathbb{R}_{>0}^n$, the generalized Tate algebra $k\{r^{-1} T\}$ consists of formal power series $\sum_\nu c_\nu T^\nu$ with $|c_\nu| r^\nu \to 0$, normed by the multiplicative Gauss norm.

Let $(k, |\cdot|)$ be a complete non-Archimedean valued field, let $n \ge 0$, and let $r = (r_1, \dots, r_n) \in \mathbb{R}_{>0}^n$ be a positive polyradius. Write $r^\nu = \prod_{i=1}^n r_i^{\nu_i}$ for multi-indices $\nu = (\nu_1, \dots, \nu_n) \in \mathbb{Z}_{\ge 0}^n$. The **generalized Tate algebra** of polyradius $r$ is the $k$-subalgebra of $k[[T_1, \dots, T_n]]$ defined by

$$k\{r_1^{-1} T_1, \dots, r_n^{-1} T_n\} = \left\{ \sum_{\nu \in \mathbb{Z}_{\ge 0}^n} c_\nu T^\nu \in k[[T_1, \dots, T_n]] : \lim_{|\nu| \to \infty} |c_\nu| r^\nu = 0 \right\}.$$

When $r = (1, \dots, 1)$, this is the **strictly convergent power series algebra** (classical **Tate algebra**) $T_n(k) = k\langle T_1, \dots, T_n \rangle$. Equipped with the **Gauss norm**

$$\left\| \sum_\nu c_\nu T^\nu \right\|_r = \max_{\nu \in \mathbb{Z}_{\ge 0}^n} |c_\nu| r^\nu,$$

the algebra $k\{r^{-1} T\}$ is a uniform non-Archimedean $k$-Banach algebra whose Gauss norm is multiplicative: $\|fg\|_r = \|f\|_r \|g\|_r$ for all $f, g \in k\{r^{-1} T\}$. In particular, $\|\cdot\|_r$ defines a canonical point (the **Gauss point**) in $\mathcal{M}(k\{r^{-1} T\})$, and $k\{r^{-1} T\}$ is an integral domain.

## Depends on

- [Non-Archimedean Banach algebra](nonarchimedean-banach-algebra.md)
- [Spectral seminorm and uniform Banach algebra](spectral-seminorm-and-uniform-banach-algebra.md)
- [Power series identities over complete non-archimedean fields](../../../../NumberTheory/p-adic-numbers/power-series-identities-over-complete-nonarchimedean-fields.md)

## Proof depends on

None.

## Sources

- Siegfried Bosch, Ulrich Güntzer, and Reinhold Remmert, *Non-Archimedean Analysis*, Grundlehren der mathematischen Wissenschaften 261, Springer, 1984 ([doi:10.1007/978-3-642-52229-1](https://doi.org/10.1007/978-3-642-52229-1)), Section 5.1.1, pp. 193–196.
- Vladimir G. Berkovich, *Spectral Theory and Analytic Geometry over Non-Archimedean Fields*, Mathematical Surveys and Monographs 33, American Mathematical Society, 1990 ([doi:10.1090/surv/033](https://doi.org/10.1090/surv/033)), Section 2.1, pp. 21–22.
- Siegfried Bosch, *Lectures on Formal and Rigid Geometry*, Lecture Notes in Mathematics 2105, Springer, 2014 ([doi:10.1007/978-3-319-04417-0](https://doi.org/10.1007/978-3-319-04417-0)), Section 2.2, Proposition 1–3, pp. 13–15.
