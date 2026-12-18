# Pack-Byers Brown Higher-Order Coalescence Conditions

Near a two-particle coalescence, every angular-momentum component of a Coulomb eigenfunction that starts at order $r^l$ has its next coefficient fixed: the ratio is $-Z/(l+1)$ at a nucleus of charge $Z$ and $1/(2(l+1))$ at an electron pair.

Let $H=-\frac12\sum_{i=1}^N\Delta_i-\sum_{i,A}Z_A|x_i-R_A|^{-1}+\sum_{i<j}|x_i-x_j|^{-1}$ act on $L^2(\mathbb{R}^{3N})$ with clamped nuclei $R_A$ of charges $Z_A>0$, and let $\psi\in H^2(\mathbb{R}^{3N})$ satisfy $H\psi=E\psi$ for a real $E$.

Electron-nucleus case. Fix a nucleus $A$ with charge $Z=Z_A$ and electron $1$. Write $x_1=R_A+r\omega$ with $r>0$, $\omega\in S^2$, and let $y=(x_2,\dots,x_N)$ range over an open set $U$ on which all interparticle distances other than $|x_1-R_A|$ stay bounded away from zero for $r$ small. Assume the two-particle analytic structure hypothesis: near $\{r=0\}\times U$ one has $\psi=F+rG$ with $F,G$ real-analytic in $(x_1,y)$. Expand

$$
\psi(R_A+r\omega,y)=\sum_{l\ge 0}\sum_{m=-l}^{l}f_{lm}(r,y)Y_{lm}(\omega).
$$

Then for every $(l,m)$ there are analytic functions $a_{lm},b_{lm}$ on $U$ with $f_{lm}(r,y)=r^l\bigl(a_{lm}(y)+b_{lm}(y)r+O(r^2)\bigr)$ as $r\to 0^+$, and

$$
b_{lm}(y)=-\frac{Z}{l+1}\,a_{lm}(y).
$$

Electron-electron case. For electrons $1,2$ put $r\omega=x_1-x_2$ and $X=\frac12(x_1+x_2)$, hold $X$ and $x_3,\dots,x_N$ in an open set where every other distance (including both electrons to every nucleus) is bounded away from zero, and assume the same structure $\psi=F+rG$ with $F,G$ analytic. Then the components satisfy $f_{lm}=r^l(a_{lm}+b_{lm}r+O(r^2))$ with

$$
b_{lm}=\frac{1}{2(l+1)}\,a_{lm}.
$$

For $l=0$ these are Kato's cusp conditions $b_{00}=-Za_{00}$ and $b_{00}=\frac12a_{00}$.

## Context

These relations show that the singular Coulomb terms fix the first odd power in every angular channel at a coalescence, not only in the spherical one. They constrain explicitly correlated factors and Slater-type basis functions in quantum chemistry.

## Depends on

None.

## Proof depends on

None.

## Expansion

Insert the expansion into $(H-E)\psi=0$ and project onto $Y_{lm}$. In the electron-nucleus case, $-\frac12\Delta_{x_1}(r^{l+1}Y_{lm})=-(l+1)r^{l-1}Y_{lm}$, while $-Zr^{-1}$ is rotation invariant and maps $a_{lm}r^lY_{lm}$ to $-Za_{lm}r^{l-1}Y_{lm}$; all remaining terms (spectator Laplacians, the smooth part of the potential, $E$) contribute only at order $r^l$ or higher. Matching the coefficient of $r^{l-1}Y_{lm}$ gives $(l+1)b_{lm}+Za_{lm}=0$. In the pair case the change of variables gives $\Delta_1+\Delta_2=\frac12\Delta_X+2\Delta_r$, so the same matching yields $-2(l+1)b_{lm}+a_{lm}=0$. Prerequisites include the spherical-harmonic decomposition with term-by-term differentiation, the radial Laplacian on $r^kY_{lm}$, and the analytic-structure theorem for Coulomb eigenfunctions near two-particle coalescences (Fournais, Hoffmann-Ostenhof, Hoffmann-Ostenhof and Sorensen), which justifies the expansion hypothesis.

## Sources

- R. T. Pack and W. Byers Brown, Cusp conditions for molecular wavefunctions, J. Chem. Phys. 45 (1966) 556-559. [doi:10.1063/1.1727605](https://doi.org/10.1063/1.1727605)
