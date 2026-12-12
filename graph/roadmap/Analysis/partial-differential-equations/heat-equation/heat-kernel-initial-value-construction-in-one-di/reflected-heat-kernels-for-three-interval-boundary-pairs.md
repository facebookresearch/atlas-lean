# Reflected heat kernels for three interval boundary pairs

Consider $u_t=k u_{xx}$ on $0<x<L$, $t>0$, with $k,L>0$ and homogeneous boundary conditions. Assign each endpoint a sign: $-1$ for Dirichlet (zero value) and $+1$ for Neumann (zero spatial derivative). Write $s_0,s_L$ for the left and right signs. For the Dirichlet–Dirichlet, Neumann–Neumann and Dirichlet–Neumann problems, respectively, a solution with initial value $g$ is

$$u(x,t)=\int_0^L K_t(x,y)g(y)\,dy,$$

$$K_t(x,y)=\sum_{n\in\mathbb Z}(s_0s_L)^n\bigl[G_t(x-y-2nL)+s_0G_t(x+y-2nL)\bigr],\qquad G_t(v)=\frac{e^{-v^2/(4kt)}}{\sqrt{4\pi kt}}.$$

Sufficient hypotheses for a continuous initial trace on the closed interval are that $g$ is real and continuous on $[0,L]$ and vanishes at each Dirichlet endpoint. The two equal-sign problems have no alternating sign between successive translates. In the mixed problem each translation by $2L$ reverses the sign.

## Depends on

- [Gaussian solution of the diffusion equation on the line](../fick-diffusion/gauss.md): the image terms use the mass-one line kernel of diffusivity $k$.
- [Classical time derivative](../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md): the heat equation differentiates in time at fixed spatial position.

## Proof depends on

- [The heat solution at positive times](heat-solution-of-pos.md): extend $g$ by setting $H(y+2nL)=(s_0s_L)^n g(y)$ and $H(-y+2nL)=s_0(s_0s_L)^n g(y)$ for $0<y<L$. Each copy is bounded and the endpoint hypotheses give a continuous extension at the joins. In the convolution $G_t*H$, split the line into these translated intervals and their reflections. Changing variables on each gives the displayed pair of terms. For $x,y\in[0,L]$ both absolute arguments are at least $2(|n|-1)L$ for $|n|\ge2$; the Gaussian tail therefore makes the image sum absolutely and uniformly convergent at fixed $t>0$.
- [Time derivative of the time-scaled heat solution](heat-solution-has-deriv-at-time-scaled.md): the continuous bounded extension yields a solution of $u_t=ku_{xx}$ by the line heat formula evaluated at time $kt$. The even Gaussian preserves $H(-x)=s_0H(x)$ and $H(2L-x)=s_LH(x)$. For positive time an odd reflection forces the value to vanish at its center, and an even reflection forces the derivative to vanish. The shift rule $H(x+2L)=s_0s_LH(x)$ is the composition of the two wall reflections.
- [Initial trace of the time-scaled heat solution](heat-solution-tendsto-zero-scaled.md): the initial trace is $H(x)=g(x)$ on the original interval. Joint continuity there at time zero also follows from uniform continuity of the bounded periodic extension (period $4L$ always suffices): split the mass-one Gaussian integral of $H(x-v)-H(x)$ into $|v|<\eta$ and its complement. The first part is bounded by the modulus of continuity at $\eta$; the outer Gaussian mass tends to zero for fixed $\eta$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=132), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). Deriving these kernels by continuation is posed as an exercise in Chapter 3, Problem 5(a–c), printed p. 122. The line Gaussian convention is (1)–(3) on p. 120; compare the single-wall reflection formulas (3.2.4)–(3.2.7), p. 107.
