# Continuous dependence with Robin nutrient supply

Consider the [Cahn–Hilliard–nutrient model with chemotaxis and active transport](../global-weak-solutions-of-the-cahn-hilliard-nutrient-model-with-robin-supply.md) under the hypotheses there. Take two [weak solutions](weak-formulation-with-robin-nutrient-supply.md) $(\varphi_i,\mu_i,\sigma_i)$ in the regularity class of the global existence theorem. In the norms below, $L^p(X)$ means $L^p(0,T;X)$, $L^2=L^2(\Omega)$ and the supremum is over $s\in[0,T]$.

**Theorem (continuous dependence and uniqueness).** If $d \le 4$, $h$ is Lipschitz and $m \equiv n \equiv 1$, then two weak solutions with data $(\varphi_{0,i}, \sigma_{0,i}, \sigma_{\infty,i})$ satisfy

$$
\sup_{s \le T}\big(\|\sigma_1 - \sigma_2\|_{L^2}^2 + \|\varphi_1 - \varphi_2\|_{L^2}^2\big) + \|\mu_1 - \mu_2\|_{L^2(L^2)}^2 + \|\nabla(\sigma_1 - \sigma_2)\|_{L^2(L^2)}^2 + \|\nabla(\varphi_1 - \varphi_2)\|_{L^2(L^2)}^2 \le C\big(\|\sigma_{0,1} - \sigma_{0,2}\|_{L^2}^2 + \|\varphi_{0,1} - \varphi_{0,2}\|_{L^2}^2 + \|\sigma_{\infty,1} - \sigma_{\infty,2}\|_{L^2(L^2(\Gamma))}^2\big),
$$

with $C$ depending on $\|\sigma_i\|_{L^\infty(L^2)}$, $T$ and the parameters; in particular weak solutions are unique.

The parameters here include the domain, dimension, coefficient bounds and Lipschitz constants of $h$ and $\Psi'$.

## Depends on

- [Model, data and solution regularity](../global-weak-solutions-of-the-cahn-hilliard-nutrient-model-with-robin-supply.md)
- [Weak formulation with Robin nutrient supply](weak-formulation-with-robin-nutrient-supply.md)

## Proof depends on

- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)

## Sources

- Harald Garcke and Kei Fong Lam, *Well-posedness of a Cahn–Hilliard system modelling tumour growth with chemotaxis and active transport*, [arXiv:1511.06143v2](https://arxiv.org/abs/1511.06143v2) (2016), Definition 2.1 and Theorem 2.2 (pp. 7–8; the displayed estimate here omits the nonnegative term $\|\sigma_1-\sigma_2\|_{L^2(L^2(\Gamma))}^2$ on the left), §5, (5.3) and (5.7) (pp. 18–20). The arXiv listing for v2, dated 25 May 2016, reports acceptance for publication (listing read 19 December 2026).
