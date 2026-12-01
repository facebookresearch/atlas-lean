# Well-posedness of nonlocal age- and space-structured epidemic models

Let $\Omega \subset \mathbb R^2$ be a bounded domain with smooth boundary, $0 < a_{\max} < \infty$ the maximal age, $\mathcal I = (0, a_{\max})$, $H = L^2(\Omega)^n$ and $V = H^1(\Omega)^n$. A vector $y(t, a, x) \in \mathbb R^n$ of epidemic compartments (for instance $S, V, I, R$) evolves by

$$ (\partial_t + \partial_a) y + L(a,x)\, y + \Lambda(a,x,y)\, y + K(u)\, y = \sigma(a) \Delta y, \qquad y(0,\cdot,\cdot) = y_0, \qquad y(t,0,x) = \int_0^{a_{\max}} \beta(\alpha,x)\, y(t,\alpha,x)\, d\alpha, $$

with homogeneous Neumann conditions on $\partial\Omega$. Here $L$ collects the linear transitions (recovery, waning, death), $\sigma$ is a diagonal matrix of age-dependent diffusion rates, the renewal condition at $a = 0$ encodes births with fertility matrix $\beta$, $K(u)$ is a control term linear in a vaccination rate $u$, and the infection operator is nonlocal in age and space:

$$ \Lambda(a,x,y)^{hi} = \int_0^{a_{\max}} \int_\Omega k^{hij}(a,\alpha,x,\xi)\, y_j(\alpha,\xi)\, d\xi\, d\alpha, $$

where $k^{hij}$ is the rate at which infectives of type $j$ at age $\alpha$ and position $\xi$ move susceptibles of type $i$ at $(a,x)$ into class $h$.

**Linear problem.** Assume $\beta \in C(\bar{\mathcal I}, L^\infty(\Omega)^{n\times n})$, $L \in C(\bar{\mathcal I}, L^\infty(\Omega)^{n\times n})$ (only boundedness of $L$ is needed: the source also prints that the entries of $L$ are uniformly bounded away from zero, which its own SVIR example below violates because that $L$ has zero entries, and its proof uses this only for the Gårding inequality $\int_\Omega \sigma|\nabla u|^2 + \langle Lu, u\rangle_H \ge a\|u\|_V^2 - b\|u\|_H^2$, which holds for every bounded $L$ because $\sigma$ is bounded away from zero), $\sigma \in C(\bar{\mathcal I}, \mathbb R^{n\times n})$ diagonal with entries bounded away from zero, $y_0 \in L^2(\mathcal I, H)$ and a source $f \in L^2((0,T)\times\mathcal I, V')$. Let $U(a,s)$ be the evolution operator on $H$ of the cohort problem $\partial_a w + L(a)w - \sigma(a)\Delta w = 0$ with Neumann conditions, from age $s$ to age $a$, and let $S_f(t,\alpha)$ be the value at $(t,\alpha)$ of the solution with source $f$ along the characteristic through $(t,\alpha)$ that vanishes where this characteristic enters the domain (at age $0$ if $t > \alpha$, at time $0$ if $t \le \alpha$). Then the birth flux $B(t) = y(t, 0, \cdot)$ is the unique solution in $L^2((0,T), H)$ of the Volterra equation

$$
B(t) = \int_0^{\min(t,a_{\max})} \beta(\alpha)\,U(\alpha,0)\,B(t-\alpha)\,d\alpha + \int_{\min(t,a_{\max})}^{a_{\max}} \beta(\alpha)\,U(\alpha,\alpha-t)\,y_0(\alpha-t)\,d\alpha + \int_0^{a_{\max}} \beta(\alpha)\,S_f(t,\alpha)\,d\alpha,
$$

and $\|B\|_{L^2((0,T),H)} \le C\big(\|y_0\|_{L^2(\mathcal I,H)} + \|f\|_{L^2((0,T)\times\mathcal I,V')}\big)$ with $C$ independent of $y_0$ and $f$ (Theorem 2.11). The linear problem $(\partial_t + \partial_a) y + L y - \sigma\Delta y = f$ with this renewal condition has a unique weak solution $y \in L^2((0,T)\times\mathcal I, V) \cap C([0,T], L^2(\mathcal I, H))$ with $(\partial_t + \partial_a) y \in L^2((0,T)\times\mathcal I, V')$, bounded by $\|y_0\|$ and $\|f\|$.

**Nonlinear problem.** If in addition, for every control $0 \le u \le \bar u$, $K(u)$ is a bounded ($L^\infty$, matrix-valued) function that depends linearly on $u$ and depends on $(t,a,x)$ only through the value $u(t,a,x)$, so that $K(u)y$ is multiplication of $y$ by this function (the source's Assumption 2.14(2)), and the kernel $k$ makes $\Lambda$ satisfy $\|\Lambda(y_1) y_2\| \le c(k) \|y_1\| \|y_2\|$ in $L^2(\mathcal I, H)$, then there is $T^* \le T$, depending only on $\bar u$ and the data, such that the full model has a unique weak solution on $(0, T^*)$ in the same space, with an energy estimate.

## Expansion

Along each characteristic $t - a = t_0$ (one birth cohort), the linear equation is a parabolic problem in $x$ alone, solved by evolution operators $U(t,s)$ from standard parabolic theory. Gluing cohorts, started either from $y_0$ (for $t_0 < 0$) or from the birth flux $B(t_0)$ (for $t_0 \ge 0$), gives the solution with $B$ prescribed; integrating that representation against the fertility $\beta$ turns the renewal condition into a Volterra equation for $B$, solvable by Prüss's theory. The lack of a time derivative and an age derivative separately (only $\partial_t + \partial_a$ is controlled) is handled by Fubini over characteristics. The nonlinear problem is then a Banach fixed point for the map that freezes $\Lambda(y)$ and $K(u)$, contractive on a short interval because $\Lambda$ is bilinear and bounded. The SVIR model with vaccination, waning vaccine and natural immunity, and newborns entering $S$ is a special case. The results are Theorems 2.11, 2.13 and 2.15 of the source.

## Sources

- B. Azmi and N. Schlosser, *Optimal Control of General Nonlocal Epidemic Models with Age and Space Structure*, arXiv:2503.01466 (2025), Theorems 2.11, 2.13, 2.15. <https://doi.org/10.48550/arXiv.2503.01466> Published version: Journal of Differential Equations 464 (2026) 114250, <https://doi.org/10.1016/j.jde.2026.114250>.
