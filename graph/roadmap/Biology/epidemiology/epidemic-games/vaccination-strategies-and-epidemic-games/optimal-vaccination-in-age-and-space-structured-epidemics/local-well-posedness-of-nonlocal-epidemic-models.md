# Local well-posedness of nonlocal epidemic models

This page concerns the full nonlinear epidemic model with age and space structure, a renewal condition for births, a vaccination control and an infection term that is nonlocal in age and space. It asks whether this model has a unique weak solution, at least on a short time interval, and whether that solution obeys an energy bound.

Let $\Omega \subset \mathbb R^2$ be a bounded domain with smooth boundary, $0 < a_{\max} < \infty$ the maximal age, $\mathcal I = (0, a_{\max})$, $H = L^2(\Omega)^n$ with inner product $\langle \cdot, \cdot \rangle_H$, $V = H^1(\Omega)^n$, $V'$ the dual of $V$ with respect to the inner product of $H$, $\langle \cdot, \cdot \rangle_{V',V}$ the duality between them, and $0 < T < \infty$ a time horizon. A vector $y(t, a, x) \in \mathbb R^n$ of epidemic compartments (for instance $S, V, I, R$) evolves by the full model

$$ (\partial_t + \partial_a) y + L(a,x)\, y + \Lambda(a,x,y)\, y + K(u)\, y = \sigma(a) \Delta y, \qquad y(0,\cdot,\cdot) = y_0, \qquad y(t,0,x) = \int_0^{a_{\max}} \beta(\alpha,x)\, y(t,\alpha,x)\, d\alpha, $$

with homogeneous Neumann conditions on $\partial\Omega$. Here $L$ collects the linear transitions (recovery, waning, death), $\sigma$ is a diagonal matrix of age-dependent diffusion rates, the renewal condition at $a = 0$ encodes births with fertility matrix $\beta$, $y_0$ is the initial distribution, $K(u)$ is a control term linear in a vaccination rate $u$, and the infection operator is nonlocal in age and space:

$$ \Lambda(a,x,y)^{hi} = \int_0^{a_{\max}} \int_\Omega k^{hij}(a,\alpha,x,\xi)\, y_j(\alpha,\xi)\, d\xi\, d\alpha, $$

where $k^{hij}$ is the rate at which infectives of type $j$ at age $\alpha$ and position $\xi$ move susceptibles of type $i$ at $(a,x)$ into class $h$. The controls are the vaccination rates $u(t,a,x)$ with $0 \le u \le \bar u$ almost everywhere on $(0,T)\times\mathcal I\times\Omega$, where $\bar u > 0$ is the maximal vaccination capacity.

Assume $\beta \in C(\bar{\mathcal I}, L^\infty(\Omega)^{n\times n})$, $L \in C(\bar{\mathcal I}, L^\infty(\Omega)^{n\times n})$ (only boundedness of $L$ is needed: the source also prints that the entries of $L$ are uniformly bounded away from zero, which its own SVIR example violates because that $L$ has zero entries, and its proof uses this only for the Gårding inequality $\int_\Omega \sigma|\nabla u|^2 + \langle Lu, u\rangle_H \ge a\|u\|_V^2 - b\|u\|_H^2$, for all $u \in V$ and some constants $a, b > 0$, which holds for every bounded $L$ because $\sigma$ is bounded away from zero), $\sigma \in C(\bar{\mathcal I}, \mathbb R^{n\times n})$ diagonal with entries bounded away from zero, and $y_0 \in L^2(\mathcal I, H)$. Assume in addition that, for every control $0 \le u \le \bar u$, $K(u)$ is a bounded ($L^\infty$, matrix-valued) function that depends linearly on $u$ and depends on $(t,a,x)$ only through the value $u(t,a,x)$, so that $K(u)y$ is multiplication of $y$ by this function, and that the kernel $k$ makes $\Lambda$ satisfy $\|\Lambda(y_1) y_2\| \le c(k) \|y_1\| \|y_2\|$ in $L^2(\mathcal I, H)$ for all $y_1, y_2 \in L^2(\mathcal I, H)$, with a constant $c(k)$ depending only on $k$. The data are the coefficients $L$, $\sigma$, $\beta$, $k$ and the initial value $y_0$.

For $0 < T' \le T$, a weak solution of the full model on $(0, T')$ is a function $y \in L^2((0,T')\times\mathcal I, V) \cap C([0,T'], L^2(\mathcal I, H))$ with $(\partial_t + \partial_a) y \in L^2((0,T')\times\mathcal I, V')$ (the same space as for the linear problem with source and renewal condition, with $T'$ in place of $T$), such that for almost all $(t,a) \in (0,T')\times\mathcal I$ one has $\langle (\partial_t + \partial_a) y, v\rangle_{V',V} + \langle (L + \Lambda(y) + K(u)) y, v\rangle_H + \langle \sigma(a)\nabla y, \nabla v\rangle_{L^2(\Omega)^{2n}} = 0$ for all $v \in V$, together with $y(0,\cdot,\cdot) = y_0$ and the renewal condition. An energy estimate on $(0,T')$ is a bound $\|y\|^2_{L^2((0,T')\times\mathcal I,V)} + \|y\|^2_{C([0,T'],L^2(\mathcal I,H))} + \|(\partial_t + \partial_a) y\|^2_{L^2((0,T')\times\mathcal I,V')} \le C\|y_0\|^2_{L^2(\mathcal I,H)}$ with a constant $C$.

The source's printed weak formulation omits the term $K(u)y$ that its state equation contains; the formulation above includes it.

**Theorem.** Under these assumptions, there is $T^* \le T$, depending only on $\bar u$ and the data, such that the full model has a unique weak solution on $(0, T^*)$ in the same space, with an energy estimate.

## Remarks

The source's claims beyond the statement above. The SVIR model with vaccination, waning vaccine and natural immunity, and newborns entering $S$ is a special case (Azmi–Schlosser, Section 1.1).

## Sources

- B. Azmi and N. Schlosser, *Optimal Control of General Nonlocal Epidemic Models with Age and Space Structure*, arXiv:2503.01466 (2025), Section 1.1, Theorem 2.15. <https://doi.org/10.48550/arXiv.2503.01466> Published version: Journal of Differential Equations 464 (2026) 114250, <https://doi.org/10.1016/j.jde.2026.114250>.
