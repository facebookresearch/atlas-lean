# Shallow-ice flux from Glen's law over a variable bed

Use a shallow-ice approximation for isothermal ice with no sliding at the bed. Write $x\in\mathbb R^2$ for horizontal position and $t$ for time. The ice has thickness $h(x,t)$ above a fixed bed of elevation $b(x)$, so its surface lies at $s(x,t)=b(x)+h(x,t)$. Take a constant density $\rho>0$, gravitational acceleration of magnitude $g>0$, and constants $A>0$ (rate factor) and $n\ge 1$ (real stress exponent) in Glen's law.

At an ice-covered point ($h>0$) where $s$ is differentiable in $x$, the model defines the depth-integrated horizontal ice flux per unit width by

$$
\mathbf q(x,t)=-\frac{2A(\rho g)^n}{n+2}\,h(x,t)^{n+2}
\lvert\nabla_x s(x,t)\rvert^{n-1}\nabla_x s(x,t).
$$

The horizontal gradient here measures surface slope, not just variation in thickness. Its norm is Euclidean. For $n=1$ the factor with exponent $n-1$ is one even at zero slope.

## Depends on

- [Gradient of a function on Euclidean coordinate space](../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md)
- [Real $n$-space with the Euclidean norm](../../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)
- [Restricting the real power to nonnegative bases](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers-of-a-nonnegative-real-number/restricting-the-real-power-to-nonnegative-bases.md)

## Proof depends on

None.

## Sources

- A. H. Jarosch, C. G. Schoof and F. S. Anslow, [*Restoring mass conservation to shallow ice flow models over complex terrain*](https://tc.copernicus.org/articles/7/229/2013/tc-7-229-2013.pdf), The Cryosphere 7 (2013), §2, p. 230, (1b)–(1c) and the restriction to positive thickness immediately below, and p. 231, (10) for the slope of $b+h$. Here $x$ collects both horizontal coordinates.
- E. Bueler, [*Stable finite volume element schemes for the shallow-ice approximation*](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/229B340A46F2EE14CDEC82C5045731AE/S0022143015000039a.pdf/div-class-title-stable-finite-volume-element-schemes-for-the-shallow-ice-approximation-div.pdf), Journal of Glaciology 62 (2016), §2, p. 231, (1)–(3) and the discussion following (3), for the basal condition, integrated flux, exponent range and distinction between the two gradients. The thickness $H$ is written $h$ here.
