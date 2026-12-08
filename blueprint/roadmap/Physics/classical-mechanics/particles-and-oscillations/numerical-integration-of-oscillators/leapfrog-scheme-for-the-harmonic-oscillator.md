# Numerical dispersion of the leapfrog oscillator

For $\ddot x = -\omega^2x$ integrated by the half-step (leapfrog) scheme with step $h$, $0<\omega h<2$, every computed orbit oscillates with angular frequency $\omega_h = \tfrac{2}{h}\arcsin\tfrac{\omega h}{2}$, which exceeds $\omega$: the numerical solution runs ahead in phase, by $\omega^3h^2T/24$ to leading order after time $T$.

Let $\omega>0$ and $h>0$ with $\omega h<2$, and let $x_0$, $v_{1/2}$ be real. The scheme

$$x_{n+1} = x_n + h\,v_{n+1/2},\qquad v_{n+3/2} = v_{n+1/2} - h\omega^2x_{n+1}\qquad(n\ge0)$$

gives positions with $x_n = A\cos(n\theta+\varphi)$ for all $n\ge0$, for some real $A,\varphi$, where $\theta\in(0,\pi)$ is defined by $\cos\theta = 1-\omega^2h^2/2$, equivalently $\theta = 2\arcsin(\omega h/2)$. With $\omega_h = \theta/h$:

1. $\omega_h>\omega$ (phase advance, not lag).
2. $\omega_h = \omega\left(1+\frac{(\omega h)^2}{24}+\frac{3(\omega h)^4}{640}+O((\omega h)^6)\right)$ as $\omega h\to0$.
3. After $N$ steps, $T = Nh$, the computed phase exceeds the exact phase $\omega T$ by $(\omega_h-\omega)T = \frac{\omega^3h^2T}{24}+O(\omega^5h^4T)$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Eliminating the half-step velocities gives $x_{n+1} - 2\cos\theta\,x_n + x_{n-1} = 0$ for $n\ge1$, whose characteristic roots are $e^{\pm i\theta}$ because $|\cos\theta|<1$; the real solutions are $A\cos(n\theta+\varphi)$, fixed by $x_0$ and $x_1$. Item 1 is $\arcsin z>z$ for $0<z\le1$. Item 2 is the series $2\arcsin(u/2) = u+u^3/24+3u^5/640+O(u^7)$ at $u = \omega h$, divided by $h$. Item 3 multiplies item 2 by $T$. The step bound $\omega h<2$ is exactly the condition for real $\theta$.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Secs. 9-6 and 9-7: [Chapter 9](https://www.feynmanlectures.caltech.edu/I_09.html).
- L. Verlet, Computer "Experiments" on Classical Fluids. I. Thermodynamical Properties of Lennard-Jones Molecules, *Physical Review* 159 (1967) 98–103, [doi:10.1103/PhysRev.159.98](https://doi.org/10.1103/PhysRev.159.98).
- E. Hairer, C. Lubich and G. Wanner, Geometric numerical integration illustrated by the Störmer–Verlet method, *Acta Numerica* 12 (2003) 399–450, [doi:10.1017/S0962492902000144](https://doi.org/10.1017/S0962492902000144).
