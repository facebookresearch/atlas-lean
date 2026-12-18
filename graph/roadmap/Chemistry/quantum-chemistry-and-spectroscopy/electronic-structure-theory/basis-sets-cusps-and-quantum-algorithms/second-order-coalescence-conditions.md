# Tew Second-Order Coalescence Conditions

At an electron-electron coalescence the Schrodinger equation fixes the second-order coefficient of the spherically averaged wavefunction in terms of its coalescence value, the local potential, the energy and the spectator kinetic energy, beyond Kato's first-order cusp.

Let $H$, $\psi$ and $E$ be as for a molecular Coulomb eigenfunction, $H\psi=E\psi$, with clamped nuclei. For electrons $1,2$ put $r\omega=x_1-x_2$ with $r>0$, $\omega\in S^2$, and $X=\frac12(x_1+x_2)$, and let $y=(X,x_3,\dots,x_N)$ range over an open set $U$ on which all distances other than $|x_1-x_2|$ (including both electrons to every nucleus) are bounded away from zero. Then

$$
H=-\Delta_r+\frac1r+K+W,\qquad K=-\tfrac14\Delta_X-\tfrac12\sum_{k\ge3}\Delta_{x_k},
$$

where $W(r\omega,y)$ collects all Coulomb terms other than $1/r$ and is real-analytic near $\{r=0\}\times U$. Assume, as for two-particle coalescences, that $\psi=F+rG$ near $\{r=0\}\times U$ with $F,G$ real-analytic. Let $\bar\psi(r,y)=\frac{1}{4\pi}\int_{S^2}\psi(r\omega,y)\,d\omega$ be the spherical average. Then

$$
\bar\psi(r,y)=a(y)+b(y)\,r+c(y)\,r^2+O(r^3)\qquad(r\to0^+),
$$

with $a(y)=\psi(0,y)$, Kato's relation $b=\frac12a$, and the second-order coalescence condition

$$
c(y)=\frac{1}{6}\Bigl(\frac12a(y)+\bigl(W(0,y)-E\bigr)a(y)+(Ka)(y)\Bigr)=\frac{a(y)}{12}+\frac16\bigl(W(0,y)-E\bigr)a(y)+\frac16(Ka)(y).
$$

## Context

Second-order conditions refine the design of explicitly correlated correlation factors such as Slater-type geminals, whose short-range shape beyond the linear cusp affects basis-set convergence. They extend Kato's cusp condition to the next order in the interelectronic distance.

## Depends on

- [Pack-Byers Brown Higher-Order Coalescence Conditions](pack-byers-brown-coalescence.md)

## Proof depends on

- [Pack-Byers Brown Higher-Order Coalescence Conditions](pack-byers-brown-coalescence.md)

## Expansion

The change of variables gives $\Delta_1+\Delta_2=\frac12\Delta_X+2\Delta_r$, hence the stated form of $H$. Spherical averaging over $\omega$ commutes with $K$, with multiplication by $1/r$, and with the radial part of $\Delta_r$, while the average of $W\psi$ equals $W(0,y)a(y)+O(r)$ because $W$ is analytic and the $l\ge1$ components of $\psi$ vanish at $r=0$. Inserting $\bar\psi=a+br+cr^2+O(r^3)$ and using $\Delta_r r=2/r$ and $\Delta_r r^2=6$ gives, at order $r^{-1}$, $-2b+a=0$ (the $l=0$ case of the Pack-Byers Brown relation) and, at order $r^0$, $-6c+b+(W(0,y)-E)a+Ka=0$. The analytic-structure hypothesis justifies term-by-term differentiation and the remainder estimates. Prerequisites include the spherical mean and its commutation with the Laplacian, the analytic structure theorem near two-particle coalescences, and coefficient matching for expansions in $r$ with analytic dependence on $y$.

## Sources

- D. P. Tew, Second order coalescence conditions of molecular wave functions, J. Chem. Phys. 129 (2008) 014104. [doi:10.1063/1.2945900](https://doi.org/10.1063/1.2945900)
