# High-half-plane injectivity of the Anosov generator

**Lemma (Dyatlov–Zworski, Proposition 3.2, injectivity step).** Let $X$ generate a smooth Anosov flow $\varphi_t$ on a closed manifold $M$ of dimension $n$. On the complexified exterior-form bundle $\mathcal E=\bigoplus_{j=0}^{n}\Lambda^j T^*M\otimes\mathbb C$, put $\mathbf P=-i\mathcal L_X$, where $\mathcal L_X$ is the Lie derivative. For $t\ge0$, denote pullback of differential forms by the inverse flow $\varphi_{-t}$ by $\varphi_{-t}^*$. Fix a smooth fiber norm $|\xi|$ on $T^*M$ and a scalar pseudodifferential weight $G\in\Psi^{0+}(M)$ of arbitrarily small positive order with principal symbol $m_G(x,\xi)\log|\xi|$ for large $|\xi|$, where $m_G:T^*M\setminus 0\to[-1,1]$ is smooth and homogeneous of degree zero. For $s>0$, the anisotropic space $H^{sG}=e^{-sG}L^2(M;\mathcal E)$ embeds in the ordinary Sobolev space $H^{-s}(M;\mathcal E)$, using any fixed smooth metric and positive density for the norms. Set $\mathcal D_{sG}=\{u\in H^{sG}:\mathbf P u\in H^{sG}\}$, with $\mathbf P u$ taken distributionally.

There is a constant $C_1>0$ such that, for every $\lambda\in\mathbb C$ with $\operatorname{Im}\lambda>C_1$, every $u\in\mathcal D_{sG}$ and $f=(\mathbf P-\lambda)u$ satisfy

$$
u=i\int_0^\infty e^{i\lambda t}\varphi_{-t}^*f\,dt
$$

with convergence in $H^{-s}(M;\mathcal E)$. In particular, $\mathbf P-\lambda$ is injective on $\mathcal D_{sG}$.

**Proof.** Exponential bounds on derivatives of the flow give $\|\varphi_{-t}^*\|_{H^{-s}\to H^{-s}}\le Ce^{C_1t}$ for $t\ge0$, with constants $C>0$ and $C_1>0$ independent of $t$. Both $u$ and $f$ belong to $H^{-s}$ by the embedding. Thus $e^{i\lambda t}\varphi_{-t}^*u$ tends to zero in $H^{-s}$ as $t\to\infty$, and $e^{i\lambda t}\varphi_{-t}^*f$ is integrable in the same norm. Differentiating the pullback in the distributional sense with respect to $t$ gives

$$
\partial_t(e^{i\lambda t}\varphi_{-t}^*u)=-ie^{i\lambda t}\varphi_{-t}^*f.
$$

The pullback is strongly continuous on $H^{-s}$ by smooth approximation and the bound on bounded time intervals. Integrate the derivative from $0$ to a finite time and let that time tend to infinity to obtain the identity. If $f=0$, it gives $u=0$.

## Depends on

- [Faure–Sjöstrand anisotropic Sobolev spaces](anisotropic-sobolev-space-faure-sjostrand.md)

## Sources

- S. Dyatlov and M. Zworski, *Dynamical zeta functions for Anosov flows via microlocal analysis*, Ann. Sci. Éc. Norm. Supér. (4) 49 (2016), no. 3, 543–577, [DOI: 10.24033/asens.2290](https://doi.org/10.24033/asens.2290). In [arXiv:1306.4203v4](https://arxiv.org/abs/1306.4203v4), see §3.1, pp. 11–12, equations (3.1), (3.3)–(3.4) and the ensuing embedding and domain; Proposition 3.2 and equation (3.5), p. 13; and its proof in §3.4, pp. 17–18, for the ordinary Sobolev bound and Laplace identity.
