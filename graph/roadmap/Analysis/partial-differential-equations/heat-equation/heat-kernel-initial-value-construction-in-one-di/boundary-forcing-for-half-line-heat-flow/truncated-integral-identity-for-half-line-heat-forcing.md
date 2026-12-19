# Truncated integral identity for half-line heat forcing

**Lemma (finite-rectangle form of Ivrii’s §3.2.2 calculation, p. 108, before (3.2.13), with §3.2.3, (3.2.16), p. 110).** Fix $k,x,t,R>0$ and $0<\epsilon<t$, and put $T=t-\epsilon$. Let $u$ and $f$ be real-valued and continuous on $[0,R]\times[0,T]$. Assume that $u_\tau$, $u_y$, and $u_{yy}$ exist in the interior and extend continuously to the closed rectangle, and that $u_\tau-ku_{yy}=f$ in the interior. Write $g(y)=u(y,0)$ and use the continuous extension of $u_y$ for its wall trace.

For $z\in\mathbb R$ and $s>0$, set $G_0(z,s)=(4\pi ks)^{-1/2}\exp(-z^2/(4ks))$. Take $G(x,y,s)=G_0(x-y,s)-G_0(x+y,s)$ if $u(0,\tau)=0$ for $0<\tau<T$ (Dirichlet), or $G(x,y,s)=G_0(x-y,s)+G_0(x+y,s)$ if $u_y(0,\tau)=0$ for $0<\tau<T$ (Neumann). Put $K(y,\tau)=G(x,y,t-\tau)$. Then, with no boundary condition at $y=R$,

$$\begin{aligned}
\int_0^R K(y,T)u(y,T)\,dy
&=\int_0^R K(y,0)g(y)\,dy
+\int_0^T\!\int_0^R K(y,\tau)f(y,\tau)\,dy\,d\tau\\
&\quad+k\int_0^T\bigl(K(R,\tau)u_y(R,\tau)-K_y(R,\tau)u(R,\tau)\bigr)\,d\tau.
\end{aligned}$$

## Depends on

- [Heat data at the left end of a half-line](heat-data-at-the-left-end-of-a-half-line.md)
- [Reflected heat kernels on the positive half-line](reflected-heat-kernels-on-the-positive-half-line.md)

## Proof depends on

- [Signed endpoint term in the heat representation](signed-endpoint-term-in-the-heat-representation.md)
- [Boundary values and masses of the reflected kernels](boundary-values-and-masses-of-the-reflected-kernels.md)

## Proof

The elapsed time $t-\tau$ is at least $\epsilon$, so $K$ and its derivatives in the calculation are continuous on the rectangle. Together with the assumed continuity of $u$, its indicated derivatives, and $f$, this makes every product below absolutely integrable on its compact domain. Fubini therefore permits either order of integration, and the continuous extensions give the endpoint values for one-variable integration by parts.

By the hypothesis $u_\tau-ku_{yy}=f$, the product $K(-u_\tau+ku_{yy})$ is $-Kf$. Integrate by parts once in $\tau$ and twice in $y$ to obtain

$$\begin{aligned}
-\int_0^T\!\int_0^R Kf\,dy\,d\tau
&=\int_0^T\!\int_0^R (K_\tau+kK_{yy})u\,dy\,d\tau\\
&\quad+\int_0^R K(y,0)g(y)\,dy-\int_0^R K(y,T)u(y,T)\,dy\\
&\quad+k\int_0^T\bigl(-K(0,\tau)u_y(0,\tau)+K_y(0,\tau)u(0,\tau)\bigr)\,d\tau\\
&\quad+k\int_0^T\bigl(K(R,\tau)u_y(R,\tau)-K_y(R,\tau)u(R,\tau)\bigr)\,d\tau.
\end{aligned}$$

Each Gaussian term satisfies the heat equation in $y$ with elapsed time $s$. Substituting $s=t-\tau$ gives $K_\tau+kK_{yy}=0$, so the interior term vanishes. At $y=0$, the two products vanish separately: in the Dirichlet case $K(0,\tau)=u(0,\tau)=0$; in the Neumann case $K_y(0,\tau)=u_y(0,\tau)=0$. The kernel equalities follow by subtracting the two equal Gaussian values or adding their opposite $y$-derivatives at zero, respectively. The term at $R$ is retained. Solving for the terminal slice gives the identity.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=118), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §3.2.1, (3.2.4)–(3.2.7) and (3.2.10), p. 107, for the reflected kernels, wall traces, and symmetry; §3.2.2, p. 108, integration-by-parts display before (3.2.13), for the interior term, time slices, and wall term; Remark 3.2.1(b), p. 109, for retaining contributions from both spatial endpoints on a finite interval; §3.2.3, (3.2.16)–(3.2.17) and Remark 3.2.2, p. 110, for the source equation and its contribution to the representation.
