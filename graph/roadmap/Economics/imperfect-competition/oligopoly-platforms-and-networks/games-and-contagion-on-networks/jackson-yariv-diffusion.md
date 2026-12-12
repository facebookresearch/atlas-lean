# Jackson–Yariv diffusion threshold

In a mean-field adoption game on a random network, a behaviour introduced at a small level spreads to a positive fraction when the adoption map has slope above one at zero, and first-order shifts of neighbour degrees weakly raise the greatest adoption level that can persist and weakly lower the boundary of the basin of zero.

**Setting.** Degrees are distributed by $P$ on $\{1,2,\dots\}$ with finite mean $\langle d\rangle>0$, and a random neighbour has degree distribution $\tilde P(d)=dP(d)/\langle d\rangle$. An agent of degree $d$ with adoption cost $\kappa$ adopts iff $v(d)x\ge\kappa$, where $x$ is the probability that a random neighbour adopts and $v(d)>0$ is nondecreasing in $d$. Costs are i.i.d. with continuous distribution function $H$, $H(0)=0$, with right derivative $H'(0)$ at $0$. The mean-field adoption map is

$$
\phi(x)=\sum_{d\ge 1}\tilde P(d)\,H\big(v(d)x\big),\qquad x\in[0,1],
$$

and adoption evolves by $x_{t+1}=\phi(x_t)$. A fixed point $x^*$ is stable if $\phi(x)>x$ just below and $\phi(x)<x$ just above it, and a tipping point if the reverse holds.

**Theorem (Jackson and Yariv 2007).**

1. $\phi$ is continuous and nondecreasing with $\phi(0)=0$. If $\phi'(0)=H'(0)\sum_d\tilde P(d)v(d)>1$ and this sum is finite, then from every $x_0\in(0,1]$ the iterates converge to a fixed point at least as large as the smallest positive fixed point; if $\phi(x)<x$ for all $x\in(0,1]$, iterates converge to $0$.
2. If $\tilde P'$ first-order stochastically dominates $\tilde P$, its adoption map $\widetilde\phi$ satisfies $\widetilde\phi(x)\ge\phi(x)$ pointwise. The greatest fixed point weakly rises, and for every initial adoption level the limiting adoption level weakly rises. In the special case of a basin boundary separating convergence to zero from convergence to a positive fixed point, that boundary weakly falls; strict crossing and existence must be checked before calling it a tipping point.

## Expansion

- Monotonicity of $\phi$ makes the iteration a monotone sequence converging to the nearest fixed point in the direction of motion.
- If $\phi'(0)>1$, then $\phi(x)>x$ on a right neighbourhood of $0$, so iterates from small $x_0$ increase.
- Since $H(v(d)x)$ is nondecreasing in $d$, first-order dominance raises the expectation, and a pointwise upward shift of $\phi$ raises every iterate and the greatest fixed point and weakly lowers the boundary of the basin of zero. Individual stable and unstable crossings need not survive the shift.

## Depends on

None.

## Proof depends on

None.

## Sources

- Jackson, M. O. and Yariv, L. (2007). Diffusion of behavior and equilibrium properties in network games. American Economic Review 97(2), 92–98. [doi:10.1257/aer.97.2.92](https://doi.org/10.1257/aer.97.2.92)
