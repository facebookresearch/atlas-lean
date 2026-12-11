# Lighthill–Whitham–Richards traffic conservation law with concave fundamental diagram

The Lighthill–Whitham–Richards (LWR) model describes the density $\rho(x, t) \in [0, \rho_{\max}]$ of vehicles on a road by the scalar conservation law $\partial_t \rho + \partial_x f(\rho) = 0$, whose flux $f(\rho) = \rho\, v(\rho)$ is a concave function vanishing at $0$ and at $\rho_{\max}$.

Let $\rho_{\max} > 0$ be the maximal (jam) density and let $v : [0, \rho_{\max}] \to \mathbb{R}$ be a velocity that depends only on the density. The **fundamental diagram** is the flux $f(\rho) = \rho\, v(\rho)$, assumed to satisfy $f \in C^2([0, \rho_{\max}])$, $f(0) = f(\rho_{\max}) = 0$, and to be strictly concave. Then $f$ has a unique critical point $\rho_c \in (0, \rho_{\max})$, where $f'(\rho_c) = 0$; the value $f_{\max} = f(\rho_c)$ is the **capacity** of the road.

Given $T > 0$ and an initial density $\rho_0 \in L^\infty(\mathbb{R}; [0, \rho_{\max}])$, the **LWR traffic conservation law** is the Cauchy problem

$$
\partial_t \rho + \partial_x f(\rho) = 0 \quad \text{in } \mathbb{R} \times (0, T), \qquad \rho(\cdot, 0) = \rho_0 \quad \text{on } \mathbb{R},
$$

interpreted in the Kružkov entropy sense. The normalized Greenshields flux $f(\rho) = \rho(1 - \rho)$ on $[0, 1]$ is an instance, with $\rho_c = 1/2$ and $f_{\max} = 1/4$ ([Greenshields Flux](../../../../Physics/not-yet-classified/part-04/fundamental-diagram/greenshields-flux.md), [Capacity attainment](../../../../Physics/not-yet-classified/part-04/fundamental-diagram/greenshields-flux-capacity-attained.md)).

## Depends on

- [Integral weak solution of a scalar conservation law](../../riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/weak-solution-of-scalar-conservation-law.md)
- [Kružkov entropy solution of a multidimensional scalar conservation law](../../riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/kruzkov-entropy-solution.md)

## Proof depends on

- [Integral weak solution of a scalar conservation law](../../riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/weak-solution-of-scalar-conservation-law.md)
- [Kružkov entropy solution of a multidimensional scalar conservation law](../../riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/kruzkov-entropy-solution.md)

## Sources

- [A. Bressan, S. Čanić, M. Garavello, M. Herty, and B. Piccoli, Flows on networks: recent results and perspectives, *EMS Surv. Math. Sci.* 1 (2014), 47–111](https://doi.org/10.4171/EMSS/2), Section 3.1 (the flux $f(\rho) = \rho v(\rho)$, a $C^2$ concave function with $f(0) = f(\rho_{\max}) = 0$, normalized there to $\rho_{\max} = 1$) and Section 2.1 (strict concavity and the unique critical point).
- [M. J. Lighthill and G. B. Whitham, On kinematic waves II. A theory of traffic flow on long crowded roads, *Proc. R. Soc. Lond. A* 229 (1955), 317–345](https://doi.org/10.1098/rspa.1955.0089).
- [P. I. Richards, Shock waves on the highway, *Oper. Res.* 4 (1956), 42–51](https://doi.org/10.1287/opre.4.1.42).
