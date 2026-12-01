# McKendrick maturation model with variable ageing rate

A population is split into immature individuals, with density $n(t, a)$ in age $a \ge 0$, and mature individuals,
$x(t)$ in number, of which only the mature reproduce. Immature individuals age at a variable rate $V_a(t)$ with
$0 < V_a^{\min} \le V_a(t) \le V_a^{\max} < \infty$, die at rate $\mu(x(t))$, and mature at a random age $A \ge 0$
with probability density $K_A$; their maturation rate is the hazard rate of $A$ along the ageing path,

$$h(a(t)) = \frac{K_A(a(t))}{1 - \int_0^{a(t)} K_A(\sigma)\, d\sigma}\, \frac{d}{dt} a(t).$$

With birth rate $\beta x(t)$, $\beta > 0$, the **McKendrick maturation model with variable ageing rate** is

$$\partial_t n(t, a) + V_a(t)\, \partial_a n(t, a) = -\bigl[\mu(x(t)) + h(a)\bigr] n(t, a), \qquad V_a(t)\, n(t, 0) = \beta x(t) \ (t \ge t_0), \qquad n(t_0, a) = f(a) \ge 0,$$

$$\frac{d}{dt} x(t) = F\Bigl(x(t), \int_0^\infty h(s)\, n(t, s)\, ds\Bigr) - \gamma(x(t))\, x(t), \qquad x(0) = x_0,$$

where $F$ is the influx into the mature compartment as a function of the mature population and of the number of
individuals maturing at time $t$, and $\gamma(x(t))$ is the clearance rate of mature individuals. (The source writes the
initial condition of the mature population as $x(0) = x_0$ while the age-structured equation starts at $t_0$.)

Separately, the source specifies the following **state-dependent distributed delay equation** as an initial value
problem; no equivalence with the age-structured equations above is asserted here:

$$\frac{d}{dt} x(t) = F\bigl(x(t), \bar x(t)\bigr) - \gamma(x(t))\, x(t) \quad (t > t_0), \qquad x(s) = \rho(s) \quad (s \le t_0),$$

$$\bar x(t) = V_a(t) \int_0^\infty K_A\bigl(a_t(\varphi)\bigr) \frac{\beta x(t - \varphi)}{V_a(t - \varphi)} \exp\Bigl[-\int_{t - \varphi}^t \mu(x(s))\, ds\Bigr] d\varphi, \qquad a_t(\varphi) = \int_{t - \varphi}^t V_a(s)\, ds,$$

with $F \in C^1(\mathbb R^2, \mathbb R)$ and $\gamma \in C^1(\mathbb R, \mathbb R)$ satisfying

$$F(x, y) > 0 \ \text{if } x > 0 \text{ or } y > 0, \qquad F(0, 0) = 0, \qquad \gamma(x) < \gamma_{\max} < \infty,$$

As restrictions made by this page, $V_a : \mathbb R \to (0, \infty)$ is continuous and equals a fixed $V_a^*$ for
$t \le t_0$, with the displayed bounds holding on all of $\mathbb R$, and $\mu : \mathbb R \to [0, \infty)$ is continuous.
For the age-structured model, additionally require $S(a) = 1 - \int_0^a K_A(\sigma)\,d\sigma > 0$ for every finite
$a \ge 0$, so its hazard is defined at every finite age. This restriction excludes compactly supported densities from
the age-structured model, including the source's uniform-density example, but not from the separately specified delay
equation. The notation $h(a)$ in the source suppresses the time dependence:
at time $t$ it means $h_t(a) = V_a(t)K_A(a)/S(a)$. As a page restriction, a pair $(n,x)$ is considered for the PDE system
only when its coupling integral $\int_0^\infty h_t(s)n(t,s)\,ds$ is finite for each $t$.
The history $\rho$ is pointwise, bounded and uniformly continuous on $(-\infty, t_0]$, the class the source names as the
realistic one. The delay equation itself permits any probability density $K_A$, without the extra $S(a)>0$ restriction.
The source states its phase space as
$L_1(A)$, with $K_A = dA/d\lambda$; for $t > t_0$ the history enters $\bar x(t)$ through the weight
$K_A\bigl(\int_{t_0}^t V_a + V_a^*(t_0 - s)\bigr)$ at $s \le t_0$ (with $V_a^*$ the ageing rate assigned before $t_0$),
a shifted copy of the distribution of $A$, so classes of histories identified $A$-almost everywhere are not used here.

## Context

The source presents a formal characteristics argument connecting these systems and calls
$V_a(t)/V_a(t-\varphi)$ in its delay equation a correction factor for variable ageing rates. Those are claims of the
source, not equivalence or change-of-variables results asserted on this page. In particular, its Theorem 2.1 does not
specify a solution concept or regularity hypotheses for the transport equation. This page keeps the two displayed
systems as separate source-specified models and does not adopt that equivalence theorem.

## Depends on

## Proof depends on

## Sources

- T. Cassidy, M. Craig and A. R. Humphries, "Equivalences between age structured models and state dependent distributed delay differential equations", *Mathematical Biosciences and Engineering* 16(5) (2019), 5419–5450, <https://doi.org/10.3934/mbe.2019270>; publisher PDF read (open access), Section 2: the bounds on $V_a$, Equations (2.1), (2.2) and (2.4), Theorem 2.1 and its proof (pages 5421–5424); Section 3: Equations (3.1)–(3.3) and the phase space $L_1(A)$ (page 5425).
