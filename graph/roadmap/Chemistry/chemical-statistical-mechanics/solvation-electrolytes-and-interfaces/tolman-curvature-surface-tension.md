# Tolman Curvature Correction to Surface Tension

Combining the Gibbs adsorption equation with the Laplace relation gives an exact differential equation for the surface tension of a spherical drop as a function of its radius, and for constant Tolman length $\delta$ it yields $\gamma(R)=\gamma_\infty(1-2\delta/R+O(R^{-2}))$.

Consider a one-component fluid at fixed temperature $T>0$ and a differentiable family, parametrized by the chemical potential $\mu$, of equilibrium spherical drops of phase $\alpha$ (density $\rho^\alpha$, pressure $p^\alpha$) in phase $\beta$ (density $\rho^\beta$, pressure $p^\beta$), with $\rho^\alpha\neq\rho^\beta$. Let $R=R_s(\mu)$ be the radius of the surface of tension, assumed a $C^1$ strictly monotone function of $\mu$ ranging over $(R_0,\infty)$, let $\gamma(R)$ be the surface tension there, let $R_e$ be the equimolar radius, and let $\delta(R)=R_e-R_s$ be the Tolman length. Assume the Laplace relation $p^\alpha-p^\beta=2\gamma/R$, the Gibbs adsorption equation $d\gamma=-\Gamma_s\,d\mu$ with $\Gamma_s$ the adsorption relative to the surface of tension, and the Gibbs-Duhem relations $dp^\alpha=\rho^\alpha d\mu$, $dp^\beta=\rho^\beta d\mu$. Set $f(R)=1+\delta/R+\delta^2/(3R^2)$ and assume $1+2\delta f/R>0$ on $(R_0,\infty)$. Then

$$
\frac{1}{\gamma}\frac{d\gamma}{dR}=\frac{\dfrac{2\delta}{R^2}f(R)}{1+\dfrac{2\delta}{R}f(R)}\qquad(R>R_0).
$$

If moreover $\delta$ is a constant and $\gamma(R)\to\gamma_\infty>0$ as $R\to\infty$, then

$$
\gamma(R)=\gamma_\infty\left(1-\frac{2\delta}{R}+O(R^{-2})\right)\quad\text{as }R\to\infty.
$$

## Context

The Tolman length quantifies how surface tension depends on curvature and enters nucleation theory, where the free-energy barrier of small droplets is sensitive to corrections to the planar surface tension.

## Depends on

None.

## Proof depends on

None.

## Expansion

Counting molecules relative to the surface of tension and to the equimolar surface gives $\Gamma_sR^2=(\rho^\alpha-\rho^\beta)(R_e^3-R^3)/3$, that is $\Gamma_s=(\rho^\alpha-\rho^\beta)\delta f(R)$. Subtracting the Gibbs-Duhem relations gives $d\mu=d(p^\alpha-p^\beta)/(\rho^\alpha-\rho^\beta)=d(2\gamma/R)/(\rho^\alpha-\rho^\beta)$, so the adsorption equation becomes $d\gamma=-\delta f\,(2\,d\gamma/R-2\gamma\,dR/R^2)$, which rearranges to the stated equation using $1+2\delta f/R\neq 0$. For constant $\delta$ the right side is $2\delta/R^2+O(R^{-3})$, and integrating from $R$ to $\infty$ gives $\ln(\gamma/\gamma_\infty)=-2\delta/R+O(R^{-2})$. Prerequisites are Gibbs's thermodynamics of dividing surfaces, the chain rule along the one-parameter family, and elementary integration of an ordinary differential equation.

## Sources

- R. C. Tolman, The effect of droplet size on surface tension, J. Chem. Phys. 17 (1949) 333-337. [doi:10.1063/1.1747247](https://doi.org/10.1063/1.1747247)
