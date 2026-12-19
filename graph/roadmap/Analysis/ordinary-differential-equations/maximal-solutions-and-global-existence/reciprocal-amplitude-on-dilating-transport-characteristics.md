# Reciprocal amplitude on dilating transport characteristics

Consider the real semilinear transport equation $u_t+xu_x=-u^2$. A classical solution on an open region of the $(x,t)$-plane is a real-valued $C^1$ function on the region satisfying the equation at every point of it. Along a characteristic $x=se^t$, on any nonempty open time interval $J$ such that the points $(se^t,t)$ with $t\in J$ lie in the region and the solution vanishes at none of them, there is a constant $c$ with $1/u(se^t,t)=t+c$ for all $t\in J$.

For an open set of labels $S$ and a nonempty open time interval $J$, write $\Omega_{S,J}=\{(x,t):xe^{-t}\in S,\ t\in J\}$. A function vanishing nowhere on $\Omega_{S,J}$ is a classical solution there if and only if there is a $C^1$ function $F$ on $S$ such that $t+F(xe^{-t})\ne0$ on $\Omega_{S,J}$, $1/u(se^t,t)=t+F(s)$ for $s\in S$ and $t\in J$, and $u(x,t)=1/(t+F(xe^{-t}))$ on $\Omega_{S,J}$.

The constant profile $F(s)=-1$ gives the classical solution $u(x,t)=1/(t-1)$ for $t<1$, with $u(x,0)=-1$ and $u(x,t)\to-\infty$ as $t\uparrow1$. Every classical solution on $\mathbb R\times(-\infty,1)$ with value $-1$ at $t=0$ equals $1/(t-1)$ for $t<1$. The identically zero function is a classical solution on the whole $(x,t)$-plane.

## Remarks

The source's claims beyond the statement above. The source finds the general solution $u=(t+\varphi(xe^{-t}))^{-1}$ by integrating along the characteristics $x=Ce^t$, and for $u(x,0)=-1$ obtains $u=(t-1)^{-1}$, which blows up at $t=1$ (Ivrii, 2021, Example 2.1.6, p. 31).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=41), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.1.5, Example 2.1.6, p. 31, following the semilinear characteristic reduction on p. 30. The characterization on $\Omega_{S,J}$, the uniqueness on $\mathbb R\times(-\infty,1)$ and the zero solution are this formalization's.
