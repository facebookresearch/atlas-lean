# One-sided profiles at a stationary wave interface

Let $c_1,c_2,k>0$. A triple of profiles $F,G,H:\mathbb R\to\mathbb R$ is a triple of one-sided profiles at a stationary wave interface precisely when the profiles are $C^2$ and their extensions
$u_+(x,t)=F(t+x/c_1)+G(t-x/c_1)$ and $u_-(x,t)=H(t+x/c_2)$, defined on all of $\mathbb R^2$, are continuous and satisfy the following conditions for every real time.

Use $u_{tt}=c_1^2u_{xx}$ for $x>0$ and $u_{tt}=c_2^2u_{xx}$ for $x<0$. Join the two half-line solutions at every time by $u(0+,t)=u(0-,t)$ and $u_x(0+,t)=k u_x(0-,t)$. The one-sided traces are the values and spatial derivatives at $x=0$ of the respective profile extensions.

For incidence from the right with no incident wave from the left, write the displacement as

$$u(x,t)=\begin{cases}F(t+x/c_1)+G(t-x/c_1),&x>0,\\ H(t+x/c_2),&x<0.\end{cases}$$

## Remarks

The source's claims beyond the statement above. The source calls $G(t-x/c_1)$ the reflected wave and $H(t+x/c_2)$ the refracted wave and, when $u(x,0)=0$ for $x<0$, finds $G=-\beta F$ and $H=\alpha F$ with $\alpha=2c_2(kc_1+c_2)^{-1}$ and $\beta=(kc_1-c_2)(kc_1+c_2)^{-1}$ (Ivrii, 2021, §2.6.1, Example 2.6.5, p. 71).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=81), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.6.1, Example 2.6.5, its two interface equations, representations (a)–(b), and the characteristic diagram, p. 71; compare the two traveling profiles in (2.4.5), p. 54.
