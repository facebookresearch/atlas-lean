# Schoof Marine Ice-Sheet Instability Theorem

Schoof (2007) states that, in the leading-order boundary-layer model of a marine ice sheet, steady grounding lines satisfy a flux balance, and that a steady grounding line on a bed that deepens inland is unstable whenever surface accumulation is nonnegative.

Consider a flowline marine ice sheet on $0<x<x_g(t)$ with an ice divide at $x=0$ and a grounding line at $x=x_g(t)$. The bed lies at depth $b(x)>0$ below sea level, where $b\in{C^1}$. The parameters are the ice density $\rho_i$, the sea-water density $\rho_w>\rho_i$, gravity $g$, the Glen rate factor $A>0$, the flow exponent $n\geq1$, the sliding coefficient $C>0$, the sliding exponent $m>0$ and a continuous accumulation rate $a(x)$. Define the flotation thickness and the grounding-line flux, which Schoof (2007) derives from a boundary-layer analysis at the grounding line,

$$h_f(x)=\frac{\rho_w}{\rho_i}b(x),\qquad q_g(x)=\left(\frac{A(\rho_i g)^{n+1}(1-\rho_i/\rho_w)^n}{4^nC}\right)^{\frac{1}{m+1}}h_f(x)^{\frac{m+n+3}{m+1}},$$

and the cumulative accumulation $\mathcal{A}(x)=\int_0^x a(s)\,ds$. In the leading-order model of Schoof (2007), the thickness $h(x,t)$ satisfies mass conservation with sliding-dominated flux, the divide is a no-flux point, and the grounding line moves so that both thickness and flux match the boundary-layer conditions:

$$\partial_t h+\partial_x q=a,\qquad q=-\left(\frac{\rho_i g h}{C}\right)^{1/m}h\,\left|\partial_x(h-b)\right|^{\frac{1}{m}-1}\partial_x(h-b),$$

$$q(0,t)=0,\qquad h(x_g,t)=h_f(x_g),\qquad q(x_g,t)=q_g(x_g).$$

Schoof (2007) states three results about this model.

1. Schoof (2007) states that a steady state with grounding line at $x_g>0$ exists only if $q_g(x_g)=\mathcal{A}(x_g)$.

2. Schoof (2007) states that a steady state with $q_g'(x_g)\neq{a(x_g)}$ is linearly stable if $q_g'(x_g)>a(x_g)$ and linearly unstable if $q_g'(x_g)<a(x_g)$.

3. Differentiating $q_g$ gives

    $$q_g'(x)=\frac{m+n+3}{m+1}\,\frac{\rho_w}{\rho_i}\,\frac{q_g(x)}{h_f(x)}\,b'(x).$$

    Schoof (2007) states that, consequently, a steady grounding line with $b'(x_g)<0$ (a retrograde bed whose depth increases inland) and $a(x_g)\geq0$ is unstable, so that, with nonnegative accumulation, stable steady grounding lines can lie only where the bed does not deepen inland.

## Depends on

- [Surface balance and total glacier mass change](../glaciology/glacier-mass-budget.md)

## Proof depends on

- [Surface balance and total glacier mass change](../glaciology/glacier-mass-budget.md)

## Sources

- C. Schoof, Ice sheet grounding line dynamics: Steady states, stability, and hysteresis, *Journal of Geophysical Research: Earth Surface* 112 (2007), no. F3, F03S28, [DOI:10.1029/2006jf000664](https://doi.org/10.1029/2006jf000664), at the boundary-layer analysis that gives the grounding-line flux $q_g$ as a function of the flotation thickness, for the model and the flux formula, and the sections on steady grounding-line positions and their linear stability, including the instability of steady grounding lines on retrograde beds, for items 1-3 (not read; unverified).
