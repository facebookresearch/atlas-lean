# Endpoint displacement determines the missing profile of a half-line wave

Let $c>0$. For the homogeneous wave equation $u_{tt}=c^2u_{xx}$ on $x>0$, $t>0$, write $u(x,t)=F(x+ct)+G(x-ct)$. If the displacement at the endpoint is $u(0,t)=p(t)$, then on negative arguments the profile satisfies

$$
 G(s)=p(-s/c)-F(-s),\qquad s<0.
$$

In particular zero endpoint displacement gives $G(s)=-F(-s)$. If the initial displacement and velocity both vanish, the wave is zero for $x>ct$ and equals $p(t-x/c)$ for $0<x<ct$.

Throughout, $u$ is $C^2$ in the open quadrant, and $u,u_x,u_t$ extend continuously to its closure. Initial and boundary data are traces in this sense; this includes the finite corner values used to normalize the profiles.

## Depends on

- [Partial derivative along a coordinate axis](../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Characteristic profiles determined by initial data for a half-line wave](initial-data-determine-the-positive-characteristic-profiles.md): substitute $x=0$ in the two-profile formula; with zero initial data both positive profiles can be taken to vanish.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=77), University of Toronto APM346 textbook, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.6.1, Example 2.6.1, (2.6.8)–(2.6.11), p. 68; incident wave at a fixed endpoint, (2.6.12), p. 69.
