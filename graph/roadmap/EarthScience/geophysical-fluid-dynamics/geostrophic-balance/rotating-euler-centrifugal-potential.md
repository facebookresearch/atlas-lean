# Centrifugal potential in rotating Euler flow

Take an open region $V\subseteq\mathbb R^3$ and an open time interval $I$. Use Cartesian axes spinning about a fixed origin. Denote their constant angular velocity by $\boldsymbol\Omega\in\mathbb R^3$. At position $\mathbf x\in V$ and time $t\in I$, write $\mathbf u$ for the relative fluid velocity, $p$ for pressure, $\rho>0$ for density and $\Psi$ for gravitational potential per unit mass. Take these fields to be $C^1$ on $V\times I$. Let $\nabla$ act on $\mathbf x$ and put $D_t=\partial_t+\mathbf u\cdot\nabla$.

Suppose the inviscid fluid obeys Euler's momentum law

$$
\mathbf a_I=-\rho^{-1}\nabla p-\nabla\Psi,
$$

where $\mathbf a_I$ denotes inertial acceleration expressed in the spinning axes. Assume the frame transport rule of Vallis (sample (2.5), (2.7)): for inertial velocity $\mathbf v_I=\mathbf u+\boldsymbol\Omega\times\mathbf x$ in those axes, $\mathbf a_I=D_t\mathbf v_I+\boldsymbol\Omega\times\mathbf v_I$. See [Coriolis and centripetal terms from frame transport](../../../Physics/classical-mechanics/rigid-bodies-and-mechanisms/rotating-frames-and-the-coriolis-force/rotating-acceleration-has-deriv-at.md) for the acceleration split under this assumption.

Then the centrifugal acceleration is a spatial gradient:

$$
-\boldsymbol\Omega\times(\boldsymbol\Omega\times\mathbf x)
=\nabla\!\left(\tfrac12\lvert\boldsymbol\Omega\times\mathbf x\rvert^2\right).
$$

With geopotential $\Phi=\Psi-\tfrac12\lvert\boldsymbol\Omega\times\mathbf x\rvert^2$, the momentum law therefore reads

$$
\begin{aligned}
D_t\mathbf u+2\boldsymbol\Omega\times\mathbf u
&=-\rho^{-1}\nabla p-\nabla\Psi-\boldsymbol\Omega\times(\boldsymbol\Omega\times\mathbf x)\\
&=-\rho^{-1}\nabla p-\nabla\Phi.
\end{aligned}
$$

The final line is the momentum balance used in [Ertel's theorem](../potential-vorticity-and-baroclinic-instability/ertel-potential-vorticity-conservation.md).

## Depends on

- [Transport between spinning and inertial axes](../../../Physics/classical-mechanics/rigid-bodies-and-mechanisms/rotating-frames-and-the-coriolis-force/rotating-acceleration-has-deriv-at.md)

## Proof depends on

- [Differentiating a cross product with fixed spin](../../../Physics/classical-mechanics/rigid-bodies-and-mechanisms/rotating-frames-and-the-coriolis-force/has-deriv-at-cross-const.md)
- [Acceleration split for uniform rotation](../../../Physics/classical-mechanics/rigid-bodies-and-mechanisms/rotating-frames-and-the-coriolis-force/rotating-acceleration-decomposition.md)

## Sources

- G. K. Vallis, [*Atmospheric and Oceanic Fluid Dynamics*](https://empslocal.ex.ac.uk/people/staff/gv219/aofd/aofd-sample.pdf), 2nd ed., Cambridge University Press (2017). Numbering in the author's sample: §§2.1.1–2.1.4, pp. 12–14, (2.5)–(2.16) and text below (2.18); §2.2.1, p. 15, (2.23)–(2.24). We write $\Psi$ for the gravitational part alone and specify classical differentiability. The cross product uses the full position as in the discussion preceding (2.13).
- D. Tong, *Fluid Mechanics*, Cambridge lecture notes, PDF dated 10 June 2026, §4.3, pp. 126–127, (4.28) and the following paragraph (not read; unverified).
