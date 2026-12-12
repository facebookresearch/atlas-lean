# Ultra-singular self-similar solution of diffusion with nonlinear absorption

**Setting.** A morphogen produced at the boundary $x = 0$ of a one-dimensional tissue, diffusing and undergoing nonlinear self-enhanced degradation of order $p > 1$, is modeled by $u_t = u_{xx} - u^p$ on $x > 0$. In the limit of an infinitely strong source with zero initial data,

$$u_t = u_{xx} - u^p \ \ (x,t) \in (0,\infty)^2, \qquad u(0,t) = \infty, \qquad u(x,0) = 0,$$

which has the singular stationary solution

$$v_\infty(x) = \Big(\frac{2(p+1)}{(p-1)^2}\Big)^{\frac{1}{p-1}} x^{-\frac{2}{p-1}}.$$

Seek solutions of the form $u(x,t) = v_\infty(x)\,\phi(\zeta)$ with $\zeta = \ln(x/\sqrt t)$. The self-similar profile $\phi$ must solve

$$\phi'' + \Big(\frac{e^{2\zeta}}{2} - \frac{p+3}{p-1}\Big)\phi' + \frac{2(p+1)}{(p-1)^2}\,\phi\,(1 - \phi^{p-1}) = 0 \qquad (\zeta \in \mathbb{R}),$$

$$\phi(\zeta) \to 1,\ \phi'(\zeta) \to 0 \ \text{ as } \zeta \to -\infty; \qquad \phi(\zeta) \to 0,\ \phi'(\zeta) \to 0 \ \text{ as } \zeta \to +\infty.$$

**Theorem.** For every $p > 1$ there is a weak solution $\phi$ of the profile equation in the admissible class

$$\mathcal{A} = \{\phi \in H^1_{\mathrm{loc}}(\mathbb{R}) : \phi - \eta \in H^1(\mathbb{R}, d\mu) \text{ for every cutoff } \eta,\ 0 \le \phi \le 1\},$$

unique in $\mathcal{A}$ up to $\mu$-almost-everywhere equality. Here a *cutoff* is a smooth $\eta$ with $\eta = 1$ on $(-\infty, 0]$ and $\eta = 0$ on $[1, \infty)$, and $H^1(\mathbb{R}, d\mu)$ is the space of functions in $L^2(\mu)$ whose weak derivative exists and lies in $L^2(\mu)$, for

$$d\mu(\zeta) = \rho(\zeta)\,d\zeta, \qquad \rho(\zeta) = \exp\Big\{\frac{e^{2\zeta}}{4} - \frac{p+3}{p-1}\,\zeta\Big\}.$$

A *weak solution* is a $\phi \in L^2_{\mathrm{loc}}(\mathbb{R})$ with a weak derivative $\phi' \in L^2_{\mathrm{loc}}(\mathbb{R})$ such that $\int \phi'\,\psi'\,d\mu = \int N(\phi)\,\psi\,d\mu$ for every smooth compactly supported $\psi$, where $N(\phi) = \frac{2(p+1)}{(p-1)^2}\,\phi\,(1 - \phi^{p-1})$. Moreover $\phi \in C^\infty(\mathbb{R})$ solves the profile equation classically, $0 < \phi < 1$, $\phi$ is strictly decreasing, and $\phi$ satisfies both limit conditions.

The corresponding $u(x, t) = v_\infty(x)\,\phi(\ln(x/\sqrt t))$ is an ultra-singular self-similar solution: it is smooth on $(0, \infty)^2$ and solves $u_t = u_{xx} - u^p$ classically there, $u(x, t) \to \infty$ as $x \to 0^+$ for every $t > 0$, and $u(x, t) \to 0$ as $t \to 0^+$ for every $x > 0$.

## Remarks

The source's claims beyond the statement above. Gordon and Muratov state the result as their Theorem 1: "There exists a unique weak solution $\phi$ of (8), such that $\phi-\eta\in H^{1}(\mathbb{R},d\mu)$, with $\mu$ defined in (12), for every $\eta\in C^{\infty}(\mathbb{R})$, such that $\eta(\zeta)=1$ for all $\zeta\leq 0$ and $\eta(\zeta)=0$ for all $\zeta\geq 1$. Furthermore, $\phi\in C^{\infty}(\mathbb{R})$, satisfies (8) classically and $0<\phi<1$. In addition, $\phi$ is strictly decreasing and satisfies (9) and (10)." The bound $0 \le \phi \le 1$ is presupposed throughout their Section 2, which announces "Here we establish their existence and uniqueness for all $p>1$ within a natural class of functions": the similarity ansatz (7) is taken "for some function $0\leq\phi(\zeta)\leq 1$, which will be referred to as the self-similar profile"; the proof of Theorem 1 works in "the natural admissible class $\mathcal{A}$ defined as: $\mathcal{A}:=\{\phi\in H^{1}_{\mathrm{loc}}(\mathbb{R}):\phi-\eta\in H^{1}(\mathbb{R},d\mu),\ 0\leq\phi\leq 1\}$" (22); and its Step 5 proves uniqueness supposing "that there are two functions $\phi_{1},\phi_{2}\in\mathcal{A}$ which solve (8)".

## Sources

- P. V. Gordon and C. B. Muratov, "Self-similarity and long-time behavior of solutions of the diffusion equation with nonlinear absorption and a boundary source", Networks and Heterogeneous Media 7 (2012), no. 4, 767–780, <https://doi.org/10.3934/nhm.2012.7.767>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1201.2243v1.
- P. V. Gordon and C. B. Muratov, "Self-similarity and long-time behavior of solutions of the diffusion equation with nonlinear absorption and a boundary source", arXiv:1201.2243v1 (2012), Section 2 (similarity ansatz (7), profile equation (8), Theorem 1, Lemma 1, the admissible class (22) and Step 5 of the proof of Theorem 1), <https://arxiv.org/abs/1201.2243v1>.
