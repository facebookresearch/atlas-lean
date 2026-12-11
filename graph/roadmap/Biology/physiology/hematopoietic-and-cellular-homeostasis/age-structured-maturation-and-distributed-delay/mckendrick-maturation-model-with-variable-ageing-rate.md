# McKendrick maturation model with variable ageing rate

A population is split into immature individuals, with density $n(t, a)$ in age $a \ge 0$, and mature individuals,
$x(t)$ in number, of which only the mature reproduce. Immature individuals age at a variable rate $V_a(t)$ with
$0 < V_a^{\min} \le V_a(t) \le V_a^{\max} < \infty$, die at rate $\mu(x(t))$, and mature at a random age $A \ge 0$
with probability density $K_A$; their maturation rate is the hazard rate of $A$ along the ageing path,

$$h(a(t)) = \frac{K_A(a(t))}{1 - \int_0^{a(t)} K_A(\sigma)\, d\sigma}\, \frac{d}{dt} a(t).$$

With birth rate $\beta x(t)$, $\beta > 0$, the **McKendrick maturation model with variable ageing rate** is

$$\partial_t n(t, a) + V_a(t)\, \partial_a n(t, a) = -\bigl[\mu(x(t)) + h_t(a)\bigr] n(t, a), \qquad V_a(t)\, n(t, 0) = \beta x(t) \ (t \ge t_0), \qquad n(t_0, a) = f(a) \ge 0,$$

$$\frac{d}{dt} x(t) = F\Bigl(x(t), \int_0^\infty h_t(s)\, n(t, s)\, ds\Bigr) - \gamma(x(t))\, x(t), \qquad x(0) = x_0,$$

where $F$ is the influx into the mature compartment as a function of the mature population and of the number of
individuals maturing at time $t$, and $\gamma(x(t))$ is the clearance rate of mature individuals.

Separately, the source specifies the following **state-dependent distributed delay equation** as an initial value
problem; no equivalence with the age-structured equations above is asserted here:

$$\frac{d}{dt} x(t) = F\bigl(x(t), \bar x(t)\bigr) - \gamma(x(t))\, x(t) \quad (t > t_0), \qquad x(s) = \rho(s) \quad (s \le t_0),$$

$$\bar x(t) = V_a(t) \int_0^\infty K_A\bigl(a_t(\varphi)\bigr) \frac{\beta x(t - \varphi)}{V_a(t - \varphi)} \exp\Bigl[-\int_{t - \varphi}^t \mu(x(s))\, ds\Bigr] d\varphi, \qquad a_t(\varphi) = \int_{t - \varphi}^t V_a(s)\, ds,$$

with $F \in C^1(\mathbb R^2, \mathbb R)$ and $\gamma \in C^1(\mathbb R, \mathbb R)$ satisfying

$$F(x, y) > 0 \ \text{if } x > 0 \text{ or } y > 0, \qquad F(0, 0) = 0, \qquad \gamma(x) < \gamma_{\max} < \infty.$$

As restrictions made by this page, $V_a : \mathbb R \to (0, \infty)$ is continuous and equals a fixed $V_a^*$ for
$t \le t_0$, with the displayed bounds holding on all of $\mathbb R$, and $\mu : \mathbb R \to [0, \infty)$ is continuous.
For the age-structured model, additionally require $S(a) = 1 - \int_0^a K_A(\sigma)\,d\sigma > 0$ for every finite
$a \ge 0$. At time $t$, the hazard in the transport equation is written explicitly as
$h_t(a) = V_a(t)K_A(a)/S(a)$, using the source's Eqs. (2.2) and (2.6).
A pair $(n,x)$ is considered for the PDE system only when its coupling integral
$\int_0^\infty h_t(s)n(t,s)\,ds$ is finite for each $t$.
For the delay equation, use a pointwise bounded and uniformly continuous history $\rho$ on $(-\infty,t_0]$,
as in Section 3 of the source, and require its displayed delay integral to converge absolutely.

Solutions are classical. For the age-structured model, $n$ is jointly continuous on $[t_0,\infty)\times[0,\infty)$ and has partial derivatives in $t$ and in $a$ at every $t>t_0$, $a>0$, where the transport equation holds; the boundary condition holds for $t\ge t_0$, the initial condition for $a\ge 0$, and the equation for $x$ for $t>t_0$. In both problems $x$ is right-continuous at $t_0$. For the delay equation, $s\mapsto\mu(x(s))$ is also required to be integrable on $[t-\varphi,t]$ for every $t>t_0$ and $\varphi\ge 0$.

## Remarks

Background from the source, not part of the definition.

The source writes the initial condition of the mature population as $x(0) = x_0$ while the age-structured equation starts at $t_0$.

## Context

The source proposes a relation between these systems in Theorem 2.1. Only the two separately specified models
are defined here; neither their equivalence nor a change-of-variables theorem is asserted.

## Sources

- T. Cassidy, M. Craig and A. R. Humphries, "Equivalences between age structured models and state dependent distributed delay differential equations", *Mathematical Biosciences and Engineering* 16(5) (2019), 5419–5450, <https://doi.org/10.3934/mbe.2019270>; published version, Section 2: the bounds on $V_a$, Equations (2.1), (2.2) and (2.4), Theorem 2.1 and its proof (pages 5421–5424); Section 3: Equations (3.1)–(3.3) and the bounded uniformly continuous history class (pages 5425–5426).
