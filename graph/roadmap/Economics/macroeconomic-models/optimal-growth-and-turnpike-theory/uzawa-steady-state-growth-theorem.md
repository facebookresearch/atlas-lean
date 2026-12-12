# Uzawa's Steady-State Growth Theorem

Uzawa (1961) showed that the technical progress compatible with steady growth, under which relative factor shares stay constant whenever the capital–output ratio is constant, is exactly the progress that can be written as augmenting labor. With such progress at a constant rate and a constant saving rate, the economy converges to a balanced growth path on which capital and output grow at the sum of the rates of population growth and technical progress. Jones and Scrimgeour (2008) gave a short proof of the steady-state growth theorem in the form stated first below: on any path along which output, capital and consumption grow at constant rates, the three rates coincide and output can be written with labor-augmenting technology.

## Statement

Work with an aggregate production function $F(K, L, t)$ as in [Neoclassical and Stochastic Growth Models](neoclassical-and-stochastic-growth-models.md): $F$ is positive, continuously differentiable, homogeneous of degree one in $(K, L)$ for each $t$, and strictly concave in $K$.

1. **Steady-state growth.** Let output be $Y(t) = F(K(t), L(t), t)$, let labor grow as $L(t) = L_0 e^{n t}$ with $L_0 > 0$, and let capital accumulate as

    $$
    \dot K = Y - C - \delta K
    $$

    with consumption $C(t)$ and depreciation rate $\delta \ge 0$. Suppose that for $t \ge 0$ output, capital and consumption grow at constant exponential rates $g_Y$, $g_K$ and $g_C$, with $0 < K/Y < \infty$ and $0 < C/Y < 1$. Then $g_Y = g_K = g_C =: g$, and there is a function $G$, homogeneous of degree one, such that for every $t \ge 0$

    $$
    Y(t) = G\big(K(t), A(t) L(t)\big), \qquad A(t) = A_0 e^{(g - n) t},
    $$

    for a constant $A_0 > 0$: along such a path, technical change can be written as labor augmenting at the rate $g - n$.

2. **Representation.** Suppose moreover that $F_K, F_L > 0$ and that, for each $t$, $F_K \to \infty$ as $K / L \to 0$ and $F_K \to 0$ as $K / L \to \infty$. Then technical change is Harrod neutral if and only if it is labor augmenting: there are a function $G$, homogeneous of degree one, and a positive function $A$ with $A(0) = 1$ such that

    $$
    F(K, L, t) = G\big(K, A(t) L\big) \quad \text{for all } K, L > 0 \text{ and all } t.
    $$

3. **Stability of growth equilibrium.** Suppose $A(t) = e^{\mu t}$ with $\mu \ge 0$, and that in the growth model with constant saving rate $s$ and population growth rate $n$, with $n + \mu > 0$, the intensive form $g(\kappa) = G(\kappa, 1)$ satisfies $g(0) = 0$, $g'(\kappa) \to \infty$ as $\kappa \to 0$ and $g'(\kappa) \to 0$ as $\kappa \to \infty$. Then capital per effective worker $\kappa(t) = K(t) / (A(t) L(t))$ converges, from every initial value $\kappa(0) > 0$, to the unique $\kappa^* > 0$ with

    $$
    s \, g(\kappa^*) = (n + \mu) \kappa^*,
    $$

    and along the limiting path capital and output grow at the rate $n + \mu$ with constant capital–output ratio $s / (n + \mu)$.

## Depends on

- [Neoclassical and Stochastic Growth Models](neoclassical-and-stochastic-growth-models.md)
- [Solow Law](../solow-growth-model/solow-law.md)

## Proof depends on

- [Neoclassical and Stochastic Growth Models](neoclassical-and-stochastic-growth-models.md)
- [Solow Law](../solow-growth-model/solow-law.md)

## Expansion

1. **Equal growth rates.** Dividing the accumulation equation by $K$ gives $g_K + \delta = Y/K - C/K$, where $Y/K = (Y(0)/K(0)) e^{(g_Y - g_K) t}$ and $C/K = (C(0)/K(0)) e^{(g_C - g_K) t}$. The coefficients $Y(0)/K(0)$ and $C(0)/K(0)$ are positive and distinct because $0 < C < Y$, so comparing coefficients of linearly independent exponentials forces $g_Y - g_K = g_C - g_K = 0$.
2. **Labor-augmenting form.** With the common rate $g$, homogeneity of $F(\cdot, \cdot, 0)$ gives $Y(t) = e^{g t} F(K(0), L(0), 0) = F\big(e^{g t} K(0), e^{g t} L(0), 0\big) = F\big(K(t), e^{(g - n) t} L(t), 0\big)$, so $G = F(\cdot, \cdot, 0)$ and $A_0 = 1$ work, as in Jones and Scrimgeour.
3. **Labor augmenting implies Harrod neutral.** If $F(K, L, t) = G(K, A(t) L)$, then $K / Y = \kappa / g(\kappa)$ and $F_K = g'(\kappa)$ are both functions of $\kappa = K / (A(t) L)$ alone; since $\kappa / g(\kappa)$ is strictly increasing under strict concavity, a constant capital–output ratio fixes $\kappa$ and hence $F_K$.
4. **Harrod neutral implies labor augmenting.** Write output per worker as $y = \phi(k, t)$ with $k = K / L$. Harrod neutrality says $\phi_k = \psi(k / \phi)$ for a function $\psi$ independent of $t$. Uzawa solves this functional equation by changing variables to the capital–output ratio and integrating, which produces the function $A$ and the representation; the boundary conditions on $F_K$ make the capital–output ratio range over $(0, \infty)$ at every date, and the expansion needs this integration step with its invertibility conditions.
5. **Stability.** Under labor-augmenting progress at rate $\mu$, $\dot \kappa = s g(\kappa) - (n + \mu) \kappa$, a one-dimensional differential equation of the Solow form; concavity and the boundary conditions on $g'$ give a unique positive rest point that attracts every positive initial value.

## Sources

- Hirofumi Uzawa, "Neutral Inventions and the Stability of Growth Equilibrium", *The Review of Economic Studies* 28(2):117–124, 1961, [doi:10.2307/2295709](https://doi.org/10.2307/2295709).
- Charles I. Jones and Dean Scrimgeour, "A New Proof of Uzawa's Steady-State Growth Theorem", *The Review of Economics and Statistics* 90(1):180–182, 2008, [doi:10.1162/rest.90.1.180](https://doi.org/10.1162/rest.90.1.180).
