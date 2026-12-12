# Complex Picard operator

Let $a,b\in\mathbb C$, let $\rho,s>0$, put $D_\rho=\{z: |z-a|<\rho\}$, and let $f$ be a complex-valued function on $D_\rho\times\{w: |w-b|<s\}$. For a map $v:D_\rho\to\mathbb C$ with $|v(z)-b|<s$ for every $z\in D_\rho$, the complex Picard operator gives the map $K(v):D_\rho\to\mathbb C$,

$$
K(v)(z)=b+\int_0^1 f\bigl(a+t(z-a),\,v(a+t(z-a))\bigr)\,(z-a)\,dt ,
$$

the integral of $\zeta\mapsto f(\zeta,v(\zeta))$ along the segment from $a$ to $z$; every point $a+t(z-a)$ with $0\le t\le1$ lies in $D_\rho$. The Picard iterates are $v_0\equiv b$ and $v_{m+1}=K(v_m)$, for as long as each $v_m$ takes its values in the disc $|w-b|<s$.

## Depends on

- [Analytic initial-value problem in the complex domain](../analytic-initial-value-problem.md)

## Sources

- G. Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS GSM 140, author’s preliminary version, §2.2, (2.13), p. 36 (the operator $K$ and its iterates in the real case), carried to the complex domain through the integral equation (4.7) and the discussion of §4.1, p. 112.
