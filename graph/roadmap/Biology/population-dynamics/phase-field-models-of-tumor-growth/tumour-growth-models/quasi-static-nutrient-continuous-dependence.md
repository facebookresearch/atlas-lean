# Continuous dependence with quasi-static nutrient

Consider the [quasi-static nutrient system](quasi-static-nutrient-global-weak-solutions.md) with its hypotheses and weak formulation. Write $H^1=H^1(\Omega)$, $L^2=L^2(\Omega)$ and $L^p(X)=L^p(0,T;X)$; the supremum runs over $s\in[0,T]$.

**Theorem 2.4.** If $d \le 4$, $h$ is Lipschitz, $m \equiv 1$ and $D$ is constant, then two weak solutions with $\varphi_i \in L^\infty(0,T; H^1) \cap H^1(0,T; (H^1)^*)$, $\mu_i \in L^2(0,T; H^1)$, $\sigma_i \in L^\infty(0,T; H^1)$, initial data $\varphi_{0,i} \in H^1$ and boundary data $\sigma_{\infty,i} \in L^\infty(0,T; L^2(\Gamma))$ satisfy

$$
\sup_{s \le T}\|\varphi_1 - \varphi_2\|_{L^2}^2 + \|\mu_1 - \mu_2\|_{L^2(L^2)}^2 + \|\nabla(\varphi_1 - \varphi_2)\|_{L^2(L^2)}^2 + \|\nabla(\sigma_1 - \sigma_2)\|_{L^2(L^2)}^2 + \|\sigma_1 - \sigma_2\|_{L^2(L^2(\Gamma))}^2 \le C\big(\|\varphi_{0,1} - \varphi_{0,2}\|_{L^2}^2 + \|\sigma_{\infty,1} - \sigma_{\infty,2}\|_{L^2(L^2(\Gamma))}^2\big),
$$

with $C$ depending on $\|\sigma_i\|_{L^\infty(H^1)}$, $T$ and the parameters.

## Depends on

- [Quasi-static nutrient system and weak formulation](quasi-static-nutrient-global-weak-solutions.md)

## Proof depends on

- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)

## Sources

- Harald Garcke and Kei Fong Lam, *Well-posedness of a Cahn–Hilliard system modelling tumour growth with chemotaxis and active transport*, [arXiv:1511.06143v2](https://arxiv.org/abs/1511.06143v2) (2016), Definition 2.2 and Theorem 2.4 (pp. 8–9), §6.4 (pp. 24–26). The arXiv listing for v2, dated 25 May 2016, reports acceptance for publication (listing read 19 December 2026).
