# Global weak solutions of the Cahn–Hilliard–nutrient model with Robin supply

**Model.** In any dimension $d \ge 1$, let $\Omega \subset \mathbb{R}^d$ be a bounded Lipschitz domain (nonempty, open and connected) with boundary $\Gamma$ and outer normal $\nu$. The order parameter $\varphi$ ($\varphi = 1$ tumour, $\varphi = -1$ healthy tissue), chemical potential $\mu$ and nutrient concentration $\sigma$ satisfy

$$
\begin{aligned}
\partial_t \varphi &= \operatorname{div}\big(m(\varphi) \nabla \mu\big) + (\lambda_p \sigma - \lambda_a)\, h(\varphi),\\
\mu &= A\, \Psi'(\varphi) - B\, \Delta \varphi - \chi_\varphi\, \sigma,\\
\partial_t \sigma &= \operatorname{div}\big(n(\varphi)(\chi_\sigma \nabla \sigma - \chi_\varphi \nabla \varphi)\big) - \lambda_c\, \sigma\, h(\varphi),
\end{aligned}
$$

in $\Omega \times (0, T)$, with $\nabla\varphi \cdot \nu = \nabla \mu \cdot \nu = 0$ and the Robin nutrient supply $n(\varphi)\chi_\sigma \nabla \sigma \cdot \nu = K(\sigma_\infty - \sigma)$ on $\Gamma$. Here $\lambda_p$ (proliferation), $\lambda_a$ (apoptosis), $\lambda_c$ (consumption), $\chi_\varphi$ (chemotaxis and active transport) are non-negative, and $\chi_\sigma, A, B, K > 0$. The term $-\chi_\varphi \sigma$ in $\mu$ drives tumour cells up nutrient gradients (chemotaxis); the term $-\chi_\varphi \nabla \varphi$ in the nutrient flux transports nutrient towards the tumour (active transport).

**Hypotheses.** Write $H^1=H^1(\Omega)$ and $L^2=L^2(\Omega)$. Let $\varphi_0 \in H^1$, $\sigma_0 \in L^2$ and $\sigma_\infty \in L^2(0,T; L^2(\Gamma))$. The functions $m,n,h,D:\mathbb R\to\mathbb R$ are continuous with

$$
m_0 \le m \le m_1,\qquad n_0 \le n \le n_1,\qquad 0 \le h \le h_\infty,\qquad D_0\le D\le D_1
$$

for positive constants $m_0,m_1,n_0,n_1,h_\infty,D_0,D_1$. Assumption 2.1 includes $D$ for the quasi-static variant; it does not enter this system. The potential $\Psi \in C^{1,1}(\mathbb{R})$ is non-negative with globally Lipschitz derivative. For some positive $R_1,R_2,R_3$ and every $t\in\mathbb R$,

$$
\Psi(t) \ge R_1 |t|^2 - R_2,\qquad |\Psi'(t)| \le R_3(1 + |t|),\qquad A > \frac{2 \chi_\varphi^2}{\chi_\sigma R_1}.
$$

**Theorem (global weak solutions).** For every $T > 0$ there exists a [weak solution](tumour-growth-models/weak-formulation-with-robin-nutrient-supply.md) with $\varphi(0)=\varphi_0$, $\sigma(0)=\sigma_0$ and

$$
\varphi \in L^\infty(0,T; H^1) \cap H^1(0,T; (H^1)^*), \quad \mu \in L^2(0,T; H^1), \quad \sigma \in L^2(0,T; H^1) \cap L^\infty(0,T; L^2) \cap H^1(0,T; (H^1)^*).
$$

See also [continuous dependence and uniqueness](tumour-growth-models/continuous-dependence-with-robin-nutrient-supply.md) and, for quasi-static nutrient, [existence](tumour-growth-models/quasi-static-nutrient-global-weak-solutions.md) and [continuous dependence](tumour-growth-models/quasi-static-nutrient-continuous-dependence.md).

## Sources

- Harald Garcke and Kei Fong Lam, *Well-posedness of a Cahn–Hilliard system modelling tumour growth with chemotaxis and active transport*, [arXiv:1511.06143v2](https://arxiv.org/abs/1511.06143v2) (2016), (1.1), §2, Assumption 2.1, Definition 2.1 and Theorem 2.1 (pp. 6–7), Lemmas 3.1–3.2 and §4 (pp. 17–18). The arXiv listing for v2, dated 25 May 2016, reports acceptance for publication (listing read 19 December 2026).
