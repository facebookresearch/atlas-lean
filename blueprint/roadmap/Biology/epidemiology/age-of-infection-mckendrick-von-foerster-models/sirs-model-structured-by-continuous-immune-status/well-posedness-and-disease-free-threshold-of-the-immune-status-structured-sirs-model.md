# Well-posedness and disease-free threshold of the immune-status-structured SIRS model

**Model.** Immune hosts carry a continuous immune status $z \in [z_m, z_M]$, $0 \le z_m < z_M < \infty$, with density $r(t,z)$; immunity wanes deterministically at speed $g(z)$, where $g : [z_m, z_M] \to (0, K_g]$, $K_g < \infty$, is continuously differentiable (Assumption 3 of the source), and is boosted by contact with infectives. A boosting contact moves a host from status $v \in [z_m, z_M]$ to a status distributed according to the probability measure on $[v, z_M]$

$$p(\cdot, v) = c_{\max}(v)\,\delta_{z_M} + c_0(v)\,p_0(\cdot, v) + c_1(v)\,\delta_v,$$

that is, with probability $c_{\max}(v)$ to maximal immunity $z_M$, with probability $c_0(v)$ to a status $z \in (v, z_M)$ distributed with a continuous probability density $p_0(\cdot, v)$ on $(v, z_M)$, and with probability $c_1(v)$ the host is not boosted. Here $c_{\max}, c_0 : [z_m, z_M] \to [0,1]$ are continuously differentiable and $c_1 = 1 - c_{\max} - c_0$ takes values in $[0,1]$, so that each $p(\cdot, v)$ has total mass $1$. With susceptibles $S$, infectives $I$ and total population $N = S + I + \int r\,dz$,

$$S' = b(N) - \beta\frac{SI}{N} - dS + g(z_m)\,r(t,z_m), \qquad I' = \beta\frac{SI}{N} - (\gamma + d + d_I)\,I,$$

$$\partial_t r - \partial_z\big(g(z)\,r\big) = -d\,r + \beta\frac{I}{N}\Big(\int_{z_m}^{z} c_0(v)\,p_0(z,v)\,r(t,v)\,dv + c_1(z)\,r(t,z) - r(t,z)\Big),$$

with boundary condition at maximal immunity

$$g(z_M)\,r(t,z_M) = \gamma I + \beta\frac{I}{N}\int_{z_m}^{z_M} c_{\max}(v)\,r(t,v)\,dv.$$

Here recovered hosts enter at $z_M$ and hosts reaching $z_m$ lose immunity and return to $S$. The rates satisfy $\beta \ge 0$, $\gamma > 0$, $d > 0$ and $d_I \ge 0$. The birth rate $b : [0,\infty) \to [0, b_+]$ is a nonnegative bounded $C^1$ function with $b(0) = 0$ (the source's Assumption 1; its positivity proof uses $S' = b(N) + g(z_m)r \ge 0$ at $S = 0$), and there is $N^* > 0$ with $b(N) > dN$ on $(0,N^*)$, $b(N) < dN$ beyond, and $b'(N^*) < d$.

**Theorem.**

1. (Well-posedness.) For initial data $S^0 \ge 0$, $I^0 \ge 0$ and $\psi \ge 0$ in $L^1(z_m, z_M)$, not all zero, the model, written as an abstract Cauchy problem on $\mathbb R \times \mathbb R \times L^1(z_m, z_M)$ without its zero, has a unique solution on $[0, \infty)$, and the cone of nonnegative states is positively invariant.
2. (Disease-free equilibrium.) The unique disease-free equilibrium is $(S, I, r) = (N^*, 0, 0)$. With

$$R_0 = \frac{\beta}{\gamma + d + d_I}, \qquad \tilde R_0 = \frac{\beta}{\gamma + d} \ \ge R_0,$$

it is locally stable if $R_0 < 1$, unstable if $R_0 > 1$, and globally asymptotically stable if $\tilde R_0 < 1$ (for a non-lethal disease, $d_I = 0$, the two thresholds coincide).

## Remarks

In the source (Section 2.2), $p(z, v)$ is "the probability that an individual with immunity level $v$ moves to immunity level $z$", written as the combination of measures above, with $c_{\max}$, $c_0$ and $c_1$ the probabilities of a boost to $z_M$, of a boost to a level in $(v, z_M)$ according to $p_0$, and of no boost; its normalization $\int_{v}^{z_M} p(z, v)\,dz = 1$ is the total mass of that measure, atoms included, and its "$p(z, v) \in [0, 1]$" refers to these probabilities. The source writes the model, (2)–(4), with the terms $\int_{z_m}^{z} p(z, v)\,r(t, v)\,dv$ in the equation for $r$ and $\int_{z_m}^{z_M} p(z_M, v)\,r(t, v)\,dv$ in the boundary condition; for the measure $p(\cdot, v)$ these are the terms displayed above, $p(z_M, v)$ being the mass $c_{\max}(v)$ of the atom at $z_M$ (derived). With this reading the boosting terms cancel in the balance of the immune population, $R' = \gamma I - g(z_m)\,r(t, z_m) - dR$ for $R = \int r\,dz$, as the source states in Section 2.3, (5)–(6). The atom $c_1(v)\,\delta_v$ is what lets the model contain the case of no boosting, $c_{\max} \equiv c_0 \equiv 0$.

The source's state space (Section 3) is $X = \mathbb R \times \mathbb R \times L^1(z_m, z_M)$ without $(0, 0, 0)$: at the zero state the incidence $\beta SI/N$ is undefined. For nonnegative data, being nonzero means a positive total population $N(0) = S^0 + I^0 + \int \psi\,dz$.

The source also connects the model with other models. In Section 5 it discretizes the immune status by the method of lines and obtains SIRWS-type systems of ODEs with finitely many immune classes, a linear chain that it calls "a rough approximation of the PDE"; these systems are approximations of the model, not special cases. In Section 6.1, without boosting ($c_{\max} \equiv c_0 \equiv 0$), immunity lasts the fixed time $\tau = \int_{z_m}^{z_M} dz / g(z)$ for any waning speed $g$, and it obtains the classical SIRS model with constant delay $\tau$. In Section 6.2, when every boost restores maximal immunity ($c_{\max} \equiv 1$), it obtains a new system with constant delay for $d_I = 0$ and a constant total population $N \equiv 1$.

## Expansion

The immune equation mixes transport toward lower status with jumps to higher status, so it is not a size-structured model; it is written with $S$ and $I$ as a perturbation of a linear abstract Cauchy problem whose generator (transport plus boundary feedback) generates a positive semigroup, and the nonlinear terms are locally Lipschitz on the state space with $N > 0$. Positivity is proved by comparison with the variant in which boosting always restores maximal immunity, which shares its characteristic curves. At the disease-free state the $I$ equation linearizes to $I' = (\beta - (\gamma + d + d_I))I$, giving the $R_0$ threshold. Globally, $I' = \beta I(S/N - 1/R_0)$ with $S/N < 1$ drives $I$ to zero exponentially; the proof then shows that the immune mass drains back to $S$ and $N \to N^*$, and it is in controlling the population size along the way that the stronger condition $\tilde R_0 < 1$ is used.

## Sources

- Maria Vittoria Barbarossa, Gergely Röst, "Immuno-epidemiology of a population structured by immune status: a mathematical study of waning immunity and immune system boosting", arXiv:1411.3195v1 (2014). Section 2.1 (Assumptions 1 and 2), Section 2.2 (the boosting law $p$, its decomposition and normalization, Assumption 3, model (M1), equations (2)–(4)), Section 2.3 ((5)–(6)), Section 3 (the state space $X$, Theorems 3.1 and 3.2), Section 4 (Proposition 1, Theorems 4.1 and 4.2, Proposition 2), Sections 5 and 6 (the method of lines and the delay models). <https://doi.org/10.48550/arXiv.1411.3195>. Published version: Journal of Mathematical Biology 71(6-7) (2015), 1737–1770, <https://doi.org/10.1007/s00285-015-0880-5>; locators above refer to the arXiv version.
