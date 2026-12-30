# Three regions for a wall faster than the wave

Consider $9u_{tt}=u_{xx}$ on $x>-t$. At $t=0$ and $x>0$ the data are $u(x,0)=4\sin(3x)$, $u_t(x,0)=-2\cos(3x)$. Impose $u(-t,t)=u_x(-t,t)=0$ for $t>0$. In $u(x,t)=F(x+t/3)+G(x-t/3)$ the normalized profiles for positive arguments are $F(s)=\sin(3s)$ and $G(s)=3\sin(3s)$; on negative arguments both are zero. The resulting continuous solution on its open regions is

$$u(x,t)=\begin{cases}\sin(3x+t)+3\sin(3x-t),&x>|t|/3,\\\sin(3x+t),&t>0,\ -t/3<x<t/3,\\0,&t>0,\ -t<x<-t/3.\end{cases}$$

For $t>0$ the field is continuous and classical in each open region, but its first derivatives jump at $x=\pm t/3$. For negative times the entire spatial domain lies in the first region.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=84), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.6.1, worked Example 2.6.7, (2.6.28)–(2.6.32), p. 73, and (2.6.33)–(2.6.34), the piecewise solution and the figure on p. 74.
