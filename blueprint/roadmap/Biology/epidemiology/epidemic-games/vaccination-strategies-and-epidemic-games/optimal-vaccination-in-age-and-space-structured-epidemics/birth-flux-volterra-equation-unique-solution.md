# Birth-flux Volterra equation: unique solution

In a linear age- and space-structured epidemic model whose births enter through a renewal condition at age zero, the number of newborns at each time is not given in advance. This page asks whether the integral equation that this birth flux satisfies determines it, and how the flux depends on the initial data and the source.

Let $\Omega \subset \mathbb R^2$ be a bounded domain with smooth boundary, $0 < a_{\max} < \infty$ the maximal age, $\mathcal I = (0, a_{\max})$, $H = L^2(\Omega)^n$ with inner product $\langle \cdot, \cdot \rangle_H$, $V = H^1(\Omega)^n$, $V'$ the dual of $V$ with respect to the inner product of $H$, and $0 < T < \infty$ a time horizon. A vector $y(t, a, x) \in \mathbb R^n$ of epidemic compartments (for instance $S, V, I, R$) evolves by the linear problem

$$ (\partial_t + \partial_a) y + L(a,x)\, y - \sigma(a) \Delta y = f, \qquad y(0,\cdot,\cdot) = y_0, \qquad y(t,0,x) = \int_0^{a_{\max}} \beta(\alpha,x)\, y(t,\alpha,x)\, d\alpha, $$

with homogeneous Neumann conditions on $\partial\Omega$. Here $L$ collects the linear transitions (recovery, waning, death), $\sigma$ is a diagonal matrix of age-dependent diffusion rates, the renewal condition at $a = 0$ encodes births with fertility matrix $\beta$, $y_0$ is the initial distribution and $f$ is a source.

Assume $\beta \in C(\bar{\mathcal I}, L^\infty(\Omega)^{n\times n})$, $L \in C(\bar{\mathcal I}, L^\infty(\Omega)^{n\times n})$ (only boundedness of $L$ is needed: the source also prints that the entries of $L$ are uniformly bounded away from zero, which its own SVIR example violates because that $L$ has zero entries, and its proof uses this only for the Gårding inequality $\int_\Omega \sigma|\nabla u|^2 + \langle Lu, u\rangle_H \ge a\|u\|_V^2 - b\|u\|_H^2$, for all $u \in V$ and some constants $a, b > 0$, which holds for every bounded $L$ because $\sigma$ is bounded away from zero), $\sigma \in C(\bar{\mathcal I}, \mathbb R^{n\times n})$ diagonal with entries bounded away from zero, $y_0 \in L^2(\mathcal I, H)$ and a source $f \in L^2((0,T)\times\mathcal I, V')$.

Let $U(a,s)$ be the evolution operator on $H$ of the cohort problem $\partial_a w + L(a)w - \sigma(a)\Delta w = 0$ with Neumann conditions, from age $s$ to age $a$, and let $S_f(t,\alpha)$ be the value at $(t,\alpha)$ of the solution of the cohort problem with right-hand side $f$ along the characteristic through $(t,\alpha)$ (the line on which $t - a$ is constant) that vanishes where this characteristic enters the domain (at age $0$ if $t > \alpha$, at time $0$ if $t \le \alpha$).

**Theorem.** Under these assumptions, the birth flux $B(t) = y(t, 0, \cdot)$ is the unique solution in $L^2((0,T), H)$ of the Volterra equation
$$
B(t) = \int_0^{\min(t,a_{\max})} \beta(\alpha)\,U(\alpha,0)\,B(t-\alpha)\,d\alpha + \int_{\min(t,a_{\max})}^{a_{\max}} \beta(\alpha)\,U(\alpha,\alpha-t)\,y_0(\alpha-t)\,d\alpha + \int_0^{a_{\max}} \beta(\alpha)\,S_f(t,\alpha)\,d\alpha,
$$
and $\|B\|_{L^2((0,T),H)} \le C\big(\|y_0\|_{L^2(\mathcal I,H)} + \|f\|_{L^2((0,T)\times\mathcal I,V')}\big)$ with $C$ independent of $y_0$ and $f$.

## Expansion

Along each characteristic $t - a = t_0$ (one birth cohort), the linear equation is a parabolic problem in $x$ alone, solved by evolution operators $U(t,s)$ from standard parabolic theory. Gluing cohorts, started either from $y_0$ (for $t_0 < 0$) or from the birth flux $B(t_0)$ (for $t_0 \ge 0$), gives the solution with $B$ prescribed; integrating that representation against the fertility $\beta$ turns the renewal condition into a Volterra equation for $B$, solvable by Prüss's theory.

## Sources

- B. Azmi and N. Schlosser, *Optimal Control of General Nonlocal Epidemic Models with Age and Space Structure*, arXiv:2503.01466 (2025), Theorem 2.11. <https://doi.org/10.48550/arXiv.2503.01466> Published version: Journal of Differential Equations 464 (2026) 114250, <https://doi.org/10.1016/j.jde.2026.114250>.
