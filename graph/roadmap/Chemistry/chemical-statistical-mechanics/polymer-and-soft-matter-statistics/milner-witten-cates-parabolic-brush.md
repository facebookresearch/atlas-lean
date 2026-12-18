# Milner-Witten-Cates Parabolic Brush Profile

In the strong-stretching limit of a polymer brush, the requirement that chains with every free-end height reach the grafting surface in exactly $N$ segments forces the self-consistent potential to be parabolic, $U(z)=A-Bz^2$ with $B=3\pi^2/(8N^2b^2)$; in good solvent the density is parabolic and the height is proportional to $N\sigma^{1/3}$.

Consider chains of $N$ segments of length $b$ grafted at density $\sigma>0$ (chains per unit area) to the plane $z=0$, in good solvent with excluded-volume parameter $w>0$. In the strong-stretching (classical-path) approximation a chain is a path $z:[0,N]\to[0,\infty)$ whose free end is at $z(0)=z_0$ and whose grafted end is at $z(N)=0$, with free energy in units of $k_BT$

$$
\mathcal{S}[z]=\int_0^N\left(\frac{3}{2b^2}\Big(\frac{dz}{dn}\Big)^2+U(z(n))\right)dn ,
$$

where $U$ is the self-consistent potential and free ends carry no tension, $z'(0)=0$. Suppose free ends occur at all heights in $(0,h]$, $U$ is continuous and strictly decreasing on $[0,h]$, and the stationary path from every $z_0\in(0,h]$ reaches $z=0$ exactly at $n=N$ (the equal-time condition). Then:

1. $U(z)=A-Bz^2$ on $[0,h]$ for some constant $A$, with

    $$
    B=\frac{3\pi^2}{8N^2b^2},
    $$

    and the stationary paths are $z(n)=z_0\cos\big(\pi n/(2N)\big)$.

2. If, in addition, the potential is the mean-field excluded-volume field $U(z)=w\,\phi(z)$, where $\phi(z)\ge 0$ is the monomer number density, vanishing at the brush edge $z=h$ and normalized by $\int_0^h\phi(z)\,dz=N\sigma$, then

$$
\phi(z)=\frac{B}{w}\big(h^2-z^2\big)\quad(0\le z\le h),\qquad h^3=\frac{4}{\pi^2}\,w\,b^2\,\sigma\,N^3 ,
$$

so $h=(4/\pi^2)^{1/3}(wb^2)^{1/3}N\sigma^{1/3}$.

## Context

The parabolic brush is the central result of strong-stretching theory for grafted polymer layers, which stabilize colloids and control friction and adhesion. It refines the Alexander-de Gennes step-profile picture while keeping its scaling $h\propto N\sigma^{1/3}$.

## Depends on

None.

## Proof depends on

None.

## Expansion

The Euler-Lagrange equation $\frac{3}{b^2}z''=U'(z)$ has the first integral $\frac{3}{2b^2}z'^2-U(z)=-U(z_0)$, so the descent time is $N=\int_0^{z_0}\big(\tfrac{2b^2}{3}(U(z)-U(z_0))\big)^{-1/2}dz$ for every $z_0\in(0,h]$. Writing $V=U(0)-U$, which is increasing, this is an Abel integral equation for the inverse function $z(V)$, whose unique solution is $z\propto\sqrt V$, i.e. $V=Bz^2$; then $z''=-(2Bb^2/3)z$ with $z'(0)=0$ and first zero at $n=N$ gives $B$. Item 2 follows from $\phi=U/w$, the edge condition $A=Bh^2$, and $\int_0^h(h^2-z^2)\,dz=\frac23h^3$. Prerequisites: the Euler-Lagrange equation and energy integral for this action, inversion of Abel's integral equation for monotone functions, and positivity of the implied free-end distribution.

## Sources

- S. T. Milner, T. A. Witten and M. E. Cates, Theory of the grafted polymer brush, Macromolecules 21 (1988) 2610-2619, [doi:10.1021/ma00186a051](https://doi.org/10.1021/ma00186a051)
