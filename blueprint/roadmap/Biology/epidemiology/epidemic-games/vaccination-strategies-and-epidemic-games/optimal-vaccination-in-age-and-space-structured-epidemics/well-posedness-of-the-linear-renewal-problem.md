# Well-posedness of the linear renewal problem

This page concerns the linear part of an age- and space-structured epidemic model, with a given source term and births fed back through a renewal condition at age zero. It asks whether this problem has a weak solution on a whole time interval, whether that solution is unique, and how it depends on the initial data and the source.

Let $\Omega \subset \mathbb R^2$ be a bounded domain with smooth boundary, $0 < a_{\max} < \infty$ the maximal age, $\mathcal I = (0, a_{\max})$, $H = L^2(\Omega)^n$ with inner product $\langle \cdot, \cdot \rangle_H$, $V = H^1(\Omega)^n$, $V'$ the dual of $V$ with respect to the inner product of $H$, $\langle \cdot, \cdot \rangle_{V',V}$ the duality between them, and $0 < T < \infty$ a time horizon. A vector $y(t, a, x) \in \mathbb R^n$ of epidemic compartments (for instance $S, V, I, R$) evolves by

$$ (\partial_t + \partial_a) y + L(a,x)\, y - \sigma(a) \Delta y = f, \qquad y(0,\cdot,\cdot) = y_0, \qquad y(t,0,x) = \int_0^{a_{\max}} \beta(\alpha,x)\, y(t,\alpha,x)\, d\alpha, $$

with homogeneous Neumann conditions on $\partial\Omega$. Here $L$ collects the linear transitions (recovery, waning, death), $\sigma$ is a diagonal matrix of age-dependent diffusion rates, the renewal condition at $a = 0$ encodes births with fertility matrix $\beta$, $y_0$ is the initial distribution and $f$ is a source.

Assume $\beta \in C(\bar{\mathcal I}, L^\infty(\Omega)^{n\times n})$, $L \in C(\bar{\mathcal I}, L^\infty(\Omega)^{n\times n})$ (only boundedness of $L$ is needed: the source also prints that the entries of $L$ are uniformly bounded away from zero, which its own SVIR example violates because that $L$ has zero entries, and its proof uses this only for the Gårding inequality $\int_\Omega \sigma|\nabla u|^2 + \langle Lu, u\rangle_H \ge a\|u\|_V^2 - b\|u\|_H^2$, for all $u \in V$ and some constants $a, b > 0$, which holds for every bounded $L$ because $\sigma$ is bounded away from zero), $\sigma \in C(\bar{\mathcal I}, \mathbb R^{n\times n})$ diagonal with entries bounded away from zero, $y_0 \in L^2(\mathcal I, H)$ and a source $f \in L^2((0,T)\times\mathcal I, V')$.

A weak solution is a function $y$ with $(\partial_t + \partial_a) y$ taken in the weak sense, such that for almost all $(t,a) \in (0,T)\times\mathcal I$ one has $\langle (\partial_t + \partial_a) y(t,a), v\rangle_{V',V} + \langle L(a) y(t,a), v\rangle_H + \langle \sigma(a)\nabla y(t,a), \nabla v\rangle_{L^2(\Omega)^{2n}} = \langle f(t,a), v\rangle_{V',V}$ for all $v \in V$, together with $y(0,\cdot,\cdot) = y_0$ and the renewal condition.

**Theorem.** Under these assumptions, the linear problem $(\partial_t + \partial_a) y + L y - \sigma\Delta y = f$ with this renewal condition has a unique weak solution $y \in L^2((0,T)\times\mathcal I, V) \cap C([0,T], L^2(\mathcal I, H))$ with $(\partial_t + \partial_a) y \in L^2((0,T)\times\mathcal I, V')$, bounded by $\|y_0\|$ and $\|f\|$, that is, $\|y\|_{L^2((0,T)\times\mathcal I,V)} + \|y\|_{C([0,T],L^2(\mathcal I,H))} + \|(\partial_t + \partial_a) y\|_{L^2((0,T)\times\mathcal I,V')} \le C\big(\|y_0\|_{L^2(\mathcal I,H)} + \|f\|_{L^2((0,T)\times\mathcal I,V')}\big)$ with $C$ independent of $y_0$ and $f$.

## Expansion

Along each characteristic $t - a = t_0$ (one birth cohort), the linear equation is a parabolic problem in $x$ alone, solved by evolution operators $U(t,s)$ from standard parabolic theory. Gluing cohorts, started either from $y_0$ (for $t_0 < 0$) or from the birth flux $B(t_0)$ (for $t_0 \ge 0$), gives the solution with $B$ prescribed; integrating that representation against the fertility $\beta$ turns the renewal condition into a Volterra equation for $B$, solvable by Prüss's theory. The lack of a time derivative and an age derivative separately (only $\partial_t + \partial_a$ is controlled) is handled by Fubini over characteristics.

## Sources

- B. Azmi and N. Schlosser, *Optimal Control of General Nonlocal Epidemic Models with Age and Space Structure*, arXiv:2503.01466 (2025), Theorem 2.13. <https://doi.org/10.48550/arXiv.2503.01466> Published version: Journal of Differential Equations 464 (2026) 114250, <https://doi.org/10.1016/j.jde.2026.114250>.
