# Malthusian growth of a two-dimensional metastasis density with angiogenesis

**Model.** Each metastasis is described by its size $x$ and its angiogenic capacity $\theta$ (the carrying capacity set by its vasculature), and grows by the Hahnfeldt–Panigrahy–Folkman–Hlatky dynamics

$$\dot X=G(X),\qquad G(x,\theta)=\Big(ax\ln\frac{\theta}{x},\ cx-d\theta x^{2/3}\Big),$$

with $a>0$ and $0<d<c$, restricted to the square $\Omega=(1,b)^2$ with $b=(c/d)^{3/2}$, on whose boundary $\Gamma$ the field $G$ points inward and vanishes at the corner $(b,b)$. The density $\rho(t,x,\theta)$ of metastases satisfies the transport equation with a nonlocal birth boundary condition

$$\begin{cases}\partial_t\rho+\operatorname{div}(G\rho)=0,& (x,\theta)\in\Omega,\\[2pt]
-G\cdot\nu\,\rho(t,\sigma)=N(\sigma)\displaystyle\int_\Omega\beta(x,\theta)\rho(t,x,\theta)\,dx\,d\theta+f(t,\sigma),&\sigma\in\Gamma,\\[2pt]
\rho(0,\cdot)=\rho^0,\end{cases}$$

where $\beta$ is the emission rate of new metastases, $N$ the distribution of their birth sizes on $\Gamma$, and $f$ the emission by the primary tumor.

Let $\nu$ be the outward normal on $\Gamma=\partial\Omega$, $d\sigma$ [arc length on $\Gamma$](../../part-02/boundary-measure.md), and $\Phi_\tau(\sigma)$ the forward flow of $G$ started at $\sigma\in\Gamma$. The standing hypotheses (9) of the source, as [data of the model](../../part-02/data.md), are that $\beta$ is bounded, measurable and nonnegative on the plane, and $N$ is measurable, Lipschitz and nonnegative on $\Gamma$, with $\int_\Gamma N\,d\sigma=1$ and support compact in $\Gamma^*=\Gamma\setminus\{(b,b)\}$. Solutions are [weak solutions](../../part-02/is-weak-solution-3.md) in $C([0,\infty);L^1(\Omega))$. The operator $AV=-\operatorname{div}(GV)$ has the domain $\{V\in W^{\rm div}(\Omega) : -G\cdot\nu\,\gamma(V)=N\int_\Omega\beta V\}$ ([generator pairs](../../part-02/is-generator-pair.md)), where $W^{\rm div}(\Omega)=\{V\in L^1:\operatorname{div}(GV)\in L^1\}$ and $\gamma$ is the boundary trace, and $A^*$ is its [adjoint](../../part-02/is-adjoint-pair.md).

**Theorem.** Assume (9).

*(1)* (Well-posedness) For $\rho^0\in L^1(\Omega)$ and $f\in L^1((0,\infty)\times\Gamma)$ there is exactly one weak solution. There is a strongly continuous semigroup $e^{tA}$ on $L^1(\Omega)$ with generator $A$ ([generated semigroups](../../part-02/is-generated-semigroup.md)). It is positive and satisfies $\|e^{tA}\|\le e^{t\|\beta\|_{L^\infty(\Omega)}}$, and every weak solution is $\rho(t)=e^{tA}\rho^0+(\mathcal Tf)(t)$, where $\mathcal Tf$ is the weak solution with initial data $0$. If $\rho^0\ge0$ and $f\ge0$ almost everywhere, then $\rho(t)\ge0$ almost everywhere.

*(2)* (Malthusian eigenproblem) Suppose that $\int_0^\infty\int_\Gamma\beta(\Phi_\tau(\sigma))N(\sigma)\,d\sigma\,d\tau>1$, the [Malthus transform](../../part-02/malthus-transform.md) at $0$. Then the normalized eigenproblem

$$AV=\lambda V,\quad A^*\Psi=\lambda\Psi,\quad \lambda>0,\qquad \int_\Omega V\Psi\,dx\,d\theta=1,\quad \Psi\ge0,\quad \int_\Gamma N\Psi\,d\sigma=1$$

([normalized eigentriples](../../part-02/is-normalized-eigentriple.md)) has exactly one solution $(\lambda_0,V,\Psi)$. Its eigenvalue solves

$$\int_0^\infty\int_\Gamma\beta(\Phi_\tau(\sigma))N(\sigma)e^{-\lambda_0\tau}\,d\sigma\,d\tau=1,$$

and for almost every $(\tau,\sigma)\in(0,\infty)\times\Gamma$, $V(\Phi_\tau(\sigma))=C\,N(\sigma)e^{-\lambda_0\tau}/|J_\Phi(\tau,\sigma)|$ for a constant $C>0$, with $|J_\Phi(\tau,\sigma)|=-G\cdot\nu(\sigma)\exp\int_0^\tau\operatorname{div}G(\Phi_s(\sigma))\,ds$, and $\Psi(\Phi_\tau(\sigma))=e^{\lambda_0\tau}\int_\tau^\infty\beta(\Phi_s(\sigma))e^{-\lambda_0s}\,ds$. The eigentriple is unique only under its normalisations: $(\lambda_0,2V,\Psi)$ also solves $AV=\lambda V$ and $A^*\Psi=\lambda\Psi$.

*(3)* (Asymptotic behavior) If moreover $\beta-\mu\Psi\ge0$ almost everywhere on $\Omega$ for some $\mu>0$, let $\psi$ be the [trace](../../part-02/is-boundary-trace.md) of $\Psi$ on $\Gamma$. Then for $\rho^0\in L^1(\Omega)$, $f\in L^1((0,\infty)\times\Gamma)$, the weak solution $\rho$, and $m(t)=\int_\Omega\rho^0\Psi+\int_0^te^{-\lambda_0s}\int_\Gamma f(s,\sigma)\psi(\sigma)\,d\sigma\,ds$, every $t\ge0$ satisfies

$$\big\|\rho(t)e^{-\lambda_0t}-m(t)V\big\|_{L^1_\Psi}\le e^{-\mu t}\Big(\|\rho^0-m(0)V\|_{L^1_\Psi}+2\int_0^te^{-(\lambda_0-\mu)s}\int_\Gamma|f|(s,\sigma)\psi(\sigma)\,d\sigma\,ds\Big),$$

where $\|u\|_{L^1_\Psi}=\int_\Omega|u|\Psi$.

## Remarks

The [Malthusian spectral equation](../../part-02/exists-unique-malthus-transform-eq-one.md) $\int_0^\infty\int_\Gamma\beta(\Phi_\tau(\sigma))N(\sigma)e^{-\lambda\tau}\,d\sigma\,d\tau=1$ has exactly one real solution $\lambda=\lambda_0$ under the hypothesis of *(2)*, and $\lambda_0>0$.

## Expansion

Along characteristics the problem reduces to a renewal equation for the boundary flux $B(t)=\int_\Omega\beta\rho$: a metastasis born at $\sigma$ at time $s$ sits at $\Phi_{t-s}(\sigma)$ at time $t$. The spectral equation is therefore an Euler–Lotka equation, in which the mean number of offspring along a lifetime trajectory must exceed one for exponential growth. The Jacobian factor $J_\Phi=G\cdot\nu\,\exp\int_0^\tau\operatorname{div}G(\Phi_s)\,ds$ converts time since birth into phase-space density. The weighted $L^1$ estimate is a generalized relative entropy argument for the adjoint eigenfunction $\Psi$; the condition $\beta\ge\mu\Psi$ gives a uniform spectral gap. The model extends Iwata–Kawasaki–Shigesada's one-dimensional colony-size equation by letting each colony carry its own vascular state; at the stationary corner its value is $b$ and $G$ vanishes.

## Sources

- Sebastien Benzekry, "Mathematical analysis of a two-dimensional population model of metastatic growth including angiogenesis", arXiv:1009.2863 (2010), Section 2 (model, Proposition 2.1), Proposition 3.2, the normalized eigenproblem (17) and Proposition 3.3, Corollary 3.1, Proposition 4.1, Theorem 4.1 and Proposition 4.3, <https://doi.org/10.48550/arXiv.1009.2863>.
