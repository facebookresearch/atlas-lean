# Speed-three wave data and the moving wall trace

Consider the wave equation $u_{tt}=9u_{xx}$ on $x>-t$, with $u(x,0)=4\cos x$ and $u_t(x,0)=18\sin x$ for $x>0$. On the moving line $x=-t$ impose $u_x(-t,t)=0$ for every real $t$. Suppose $F,G:\mathbb{R}\to\mathbb{R}$ are differentiable and the representation $u(x,t)=F(x+3t)+G(x-3t)$ holds for all real $x,t$. The positive-argument profiles may be normalized: there is a constant $C\in\mathbb{R}$ such that $F(s)-C=-\cos s$ and $G(s)+C=5\cos s$ for $s>0$. For every real $t$, the spatial derivative on the moving line is

$$u_x(-t,t)=F'(2t)+G'(-4t),$$

and the derivative condition on the moving line becomes

$$F'(2t)+G'(-4t)=0.$$

For nonzero $t$ the two profile arguments on the wall have opposite signs: either $2t>0>-4t$ or $2t<0<-4t$.

Partial derivatives are taken along their coordinate axes, and a derivative that does not exist is assigned the value zero.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=82), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.6.1, worked Example 2.6.6, (2.6.21)–(2.6.27), p. 72; §2.3.2, characteristic representation (2.3.7), p. 46.
