# Taylor-series identifiability test

This page is about testing the structural identifiability of an analytic model from the time derivatives of its output at the initial time $t = 0$. It asks when finitely many Taylor coefficients of the output pin down the parameter, either globally or locally.

**Setting.** Consider the model

$$\dot x(t) = f(x(t),\theta) + \sum_{i=1}^{m} g_i(x(t),\theta)\,u_i(t),\qquad y(t) = h(x(t),\theta),\qquad x(0) = x_0(\theta),$$

with time $t$, state $x \in \mathbb{R}^n$, input $u = (u_1,\dots,u_m) \in \mathbb{R}^m$ (smooth functions of time, the admissible inputs), output $y \in \mathbb{R}^p$, initial state $x_0(\theta)$, and parameter $\theta$ in an open connected set $\Theta \subseteq \mathbb{R}^q$. The functions $f$, $g_i$, $h$ and $x_0$ are analytic. Write $y(\cdot\,;\theta)$ for the output of the model, as a function of time, when the parameter has the value $\theta$, and let $\theta' \in \Theta$ be a second parameter value. The model is *structurally globally identifiable* at $\theta$ if $y(\cdot\,;\theta') \equiv y(\cdot\,;\theta)$ for all admissible inputs implies $\theta' = \theta$. It is *locally identifiable* at $\theta$ if this holds for $\theta'$ in some neighbourhood of $\theta$.

Since $y$ is analytic in $t$, it is determined by its derivatives at $t = 0$. Put

$$a_k(\theta) = \left.\frac{d^k y}{dt^k}\right|_{t=0},\qquad k = 0,1,2,\dots,$$

the Taylor coefficients of the output at $t = 0$ when the parameter has the value $\theta$. Let $k_{\max}$ be a finite order up to which these coefficients are compared.

**Theorem.** If for some finite $k_{\max}$ the algebraic system $a_k(\theta') = a_k(\theta)$, $0 \le k \le k_{\max}$, has the unique solution $\theta' = \theta$ in $\Theta$, the model is structurally globally identifiable at $\theta$; uniqueness only in a neighbourhood gives local identifiability.

## Expansion

Two parameter values producing the same output for every input have the same output derivatives of every order at $t=0$, hence the same Taylor coefficients. Conversely, analyticity means the full coefficient sequence determines $y$. The test is sufficient but not necessary: no general a priori bound on the number of coefficients is available for nonlinear models, so failure at a given order does not prove non-identifiability. Known order bounds exist only for special classes: for a linear model of state dimension $n$, $2n-1$ derivatives suffice.

## Sources

- Chis OT, Banga JR, Balsa-Canto E, "Structural identifiability of systems biology models: a critical comparison of methods", PLoS One (2011), Methods: "Taylor series approach" (Eqs. (6)–(8)), <https://doi.org/10.1371/journal.pone.0027755>, PMCID PMC3222653.
