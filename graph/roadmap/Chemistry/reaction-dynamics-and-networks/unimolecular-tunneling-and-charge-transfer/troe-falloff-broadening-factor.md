# Troe Falloff Broadening-Factor Representation

Troe's falloff representation multiplies the Lindemann factor $x/(1+x)$ by a broadening factor $F(x)$; whenever the centre value lies in $(0,1]$, $F$ is squeezed between $F_{\mathrm{cent}}$ and $1$, attains $F_{\mathrm{cent}}$ only at the curve centre, and has explicit limits.

Let $k_0>0$ and $k_\infty>0$ be the low- and high-pressure rate coefficients, $[\mathrm{M}]>0$ the bath-gas concentration, and $x=k_0[\mathrm{M}]/k_\infty$ the reduced pressure. Fix constants $0<F_{\mathrm{cent}}\le 1$, $c\in\mathbb{R}$, $N>0$ and $d\ge 0$, write $\log$ for $\log_{10}$, and on the set $D=\{x>0: N-d(\log x+c)\neq 0\}$ define

$$
\log F(x)=\frac{\log F_{\mathrm{cent}}}{1+\left(\dfrac{\log x+c}{N-d(\log x+c)}\right)^2},\qquad \frac{k}{k_\infty}=\frac{x}{1+x}\,F(x).
$$

The Gilbert–Luther–Troe choice is $c=-0.4-0.67\log F_{\mathrm{cent}}$, $N=0.75-1.27\log F_{\mathrm{cent}}$ and $d=0.14$; then $N\ge 0.75>0$.

**Statement.**

1. For every $x\in D$, $F_{\mathrm{cent}}\le F(x)\le 1$, and $F(x)=F_{\mathrm{cent}}$ exactly when $\log x=-c$. If $F_{\mathrm{cent}}<1$ then $F(x)<1$ on $D$.
2. If $d=0$ then $D=(0,\infty)$ and $F(x)\to 1$ as $x\to 0^+$ and as $x\to\infty$; consequently $k/k_\infty\to 1$ as $[\mathrm{M}]\to\infty$ and $k/(k_0[\mathrm{M}])\to 1$ as $[\mathrm{M}]\to 0^+$.
3. If $d>0$ then $F(x)\to F_{\mathrm{cent}}^{\,d^2/(1+d^2)}$ as $x\to 0^+$ and as $x\to\infty$, while $F(x)\to 1$ as $\log x$ approaches the excluded value $N/d-c$.
4. For every $x\in D$, $k(x)\le k_\infty\,x/(1+x)$, that is, broadening only lowers the rate below the Lindemann curve.

## Context

Troe's representation is the standard compact parametrization of pressure-dependent unimolecular and recombination rate coefficients in combustion and atmospheric kinetic models. In Troe's theory the centre value is computed from RRKM sums and densities of states as a product of strong-collision and weak-collision broadening factors.

## Depends on

- [Lindemann–Hinshelwood Unimolecular Falloff Theorem](lindemann-hinshelwood-falloff-limits.md)

## Proof depends on

- [Lindemann–Hinshelwood Unimolecular Falloff Theorem](lindemann-hinshelwood-falloff-limits.md)

## Expansion

Since $\log F_{\mathrm{cent}}\le 0$ and the denominator $1+R(x)^2$ is at least $1$, the quotient lies in $[\log F_{\mathrm{cent}},0]$, with equality to $\log F_{\mathrm{cent}}$ iff $R(x)=0$; exponentiating gives item 1, and item 4 follows from $F\le 1$. For item 2, $R(x)=(\log x+c)/N\to\pm\infty$, so $\log F\to 0$, and the Lindemann limits of $x/(1+x)$ transfer. For item 3, $R(x)\to -1/d$ as $\log x\to\pm\infty$, so $\log F\to\log F_{\mathrm{cent}}\,d^2/(1+d^2)$, and $|R(x)|\to\infty$ near the pole $\log x=N/d-c$. Prerequisites include only real-analysis limits of rational functions composed with $\log_{10}$, plus the Lindemann reduced-pressure algebra; the RRKM computation of $F_{\mathrm{cent}}$ is a separate prerequisite not needed for these algebraic properties.

## Sources

- [J. Troe, Theory of thermal unimolecular reactions in the fall-off range. I. Strong collision rate constants, Ber. Bunsenges. Phys. Chem. 87 (1983) 161–169](https://doi.org/10.1002/bbpc.19830870217)
- [R. G. Gilbert, K. Luther and J. Troe, Theory of thermal unimolecular reactions in the fall-off range. II. Weak collision rate constants, Ber. Bunsenges. Phys. Chem. 87 (1983) 169–177](https://doi.org/10.1002/bbpc.19830870218)
