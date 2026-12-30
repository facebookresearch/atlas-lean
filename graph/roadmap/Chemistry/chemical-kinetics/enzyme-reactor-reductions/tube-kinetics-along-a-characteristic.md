# Tube kinetics along a characteristic as a batch reaction

In the [tube without diffusion](enzyme-transport-in-a-tube-without-diffusion.md) let $s,c,p$ solve the transport equations with the stated initial and inlet data, differentiable in $0<y<t$ and continuous along each characteristic back to its starting point. Fix $\eta>0$ and put $F=f(\eta)$. For $\theta\ge0$ let

$$
\hat s(\theta)=s(\varepsilon\theta,\eta+\varepsilon\theta),\quad \hat c(\theta)=\varepsilon c(\varepsilon\theta,\eta+\varepsilon\theta),\quad \hat e(\theta)=\varepsilon-\hat c(\theta),\quad \hat p(\theta)=p(\varepsilon\theta,\eta+\varepsilon\theta),
$$

with the values $F,0,\varepsilon,0$ at $\theta=0$. Here a point $(y,t)$ has the travel time $y$ as its first coordinate. Then $(\hat s,\hat c,\hat e,\hat p)$ is, on $[0,\infty)$, the [solution of the Michaelis–Menten mass-action system](../../../Biology/systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/is-solution.md) with the constants

$$
(k_1,k_b,k_2)=(1,L_s,\mu),\qquad K_M=K_s,
$$

and the initial values $\hat s(0)=F$, $\hat c(0)=0$, $\hat e(0)=\varepsilon$, $\hat p(0)=0$. The slow time $\hat e(0)\,\theta$ of the batch reaction is the travel time $y$.

So a fluid element that enters the tube at the time $\eta$ reacts like a closed batch with the substrate $f(\eta)$, and elements that enter at different times do not influence each other.

## Depends on

- [Enzyme transport in a tube without diffusion](enzyme-transport-in-a-tube-without-diffusion.md)
- [Solution of the Michaelis–Menten mass-action system](../../../Biology/systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/is-solution.md)

## Proof depends on

- [Directional derivative from the gradient](../../../Analysis/real-functions/multivariable-calculus/gradient/has-deriv-at-line-of-has-fderiv-at.md), for the derivative along the line of constant $t-y$
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md), for the derivative at $\theta=0$

## Expansion

The proof is the chain rule and a comparison of coefficients. For $\theta<0$, where the batch system asks for nothing, the functions are continued linearly.

## Sources

- A. C. Fowler, [*Convective Diffusion of an Enzyme Reaction*](https://people.maths.ox.ac.uk/fowler/papers/1977.1.pdf#page=4), *SIAM Journal on Applied Mathematics* 33 (1977), no. 2, 289–297, §3, pp. 292–293, (20)–(31), for the tube model and formal profiles only.

The comparison with the batch reaction is derived here.
