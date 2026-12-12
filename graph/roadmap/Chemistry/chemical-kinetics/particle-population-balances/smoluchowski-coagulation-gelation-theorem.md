# Smoluchowski coagulation gelation theorem for homogeneous kernels

For the Smoluchowski coagulation equation with kernel growing faster than linearly, $K(i,j)\ge c(ij)^{\lambda/2}$ with $\lambda>1$, every weak solution with positive mass loses mass in finite time (gelation); for kernels of at most linear growth, mass is conserved for all time.

Let $K:\mathbb{N}_{\ge1}^2\to[0,\infty)$ be symmetric. The discrete Smoluchowski coagulation equation for cluster concentrations $c_k(t)\ge0$, $k\ge1$, is

$$\frac{dc_k}{dt}=\frac12\sum_{i+j=k}K(i,j)\,c_ic_j-c_k\sum_{j\ge1}K(k,j)\,c_j,\qquad k\ge1 .$$

Let $M_p(t)=\sum_kk^pc_k(t)$. A *weak solution* on $[0,\infty)$ with initial datum $c(0)$, $0<M_1(0)<\infty$, is a family of continuous $c_k\ge0$ with $M_1(t)\le M_1(0)$ for all $t$, $\sum_jK(k,j)c_j\in L^1_{\mathrm{loc}}$ for every $k$, satisfying the equations in integrated form. Its gelation time is

$$T_{\mathrm{gel}}=\inf\{t\ge0:M_1(t)<M_1(0)\}\in[0,\infty].$$

*Theorem.* (1) Suppose $c\,(ij)^{\lambda/2}\le K(i,j)\le C\,ij$ for all $i,j\ge1$, with constants $c,C>0$ and $\lambda\in(1,2]$. Then every weak solution with $0<M_1(0)<\infty$ has $T_{\mathrm{gel}}<\infty$, with an upper bound depending only on $c$, $\lambda$ and the initial datum. (2) Suppose $K(i,j)\le C(i+j)$ for all $i,j$. Then for every $c(0)$ with $M_1(0)<\infty$ there is a weak solution with $M_1(t)=M_1(0)$ for all $t\ge0$, so $T_{\mathrm{gel}}=\infty$. Homogeneous kernels of degree $\lambda\le1$ of the form $K(i,j)=i^\lambda+j^\lambda$ or $(ij)^{\lambda/2}$ satisfy this bound. The same dichotomy holds for the continuous equation $\partial_tf(t,x)=\frac12\int_0^xK(x-y,y)f(t,x-y)f(t,y)\,dy-f(t,x)\int_0^\infty K(x,y)f(t,y)\,dy$ on $x>0$, with $M_1(t)=\int_0^\infty xf(t,x)\,dx$.

For the product kernel $K(i,j)=ij$ ($\lambda=2$), $\frac{d}{dt}M_2=M_2^2$ while mass is conserved, so the second moment blows up at $t=1/M_2(0)$; for monodisperse data $c_k(0)=\delta_{k1}$ this gives $T_{\mathrm{gel}}=1$.

## Context

Graduate kinetics and kinetic theory. Gelation models the formation of an infinite cluster (a gel) in polymerization and aerosol coagulation; mass that leaves the finite-size clusters is interpreted as the gel phase. Gelling solutions were constructed probabilistically by Jeon; Escobedo, Mischler and Perthame proved gelation for every weak solution by moment estimates.

## Depends on

None.

## Proof depends on

- [Mass conservation in a finite aggregation-breakage model](mass-conservation-in-a-finite-aggregation-breakage-model.md)

## Expansion

(1) Test the weak form with truncated weights $\psi_k=\min(k,A)$ and with concave weights such as $k^{\alpha}$, $\alpha<1$. Using the lower bound on $K$, this yields a time-integrated bound on a superlinear moment which, if $M_1$ were conserved on $[0,T]$, is violated once $T$ exceeds an explicit threshold; hence conservation fails before that time. (2) Truncate to $k\le N$, where mass is conserved exactly, use $K\le C(i+j)$ to bound the tail flux $\sum_{k>R}kc_k$ uniformly in $N$, and pass to the limit with no loss of mass. Missing prerequisites: weak solutions of infinite ODE systems on sequence spaces, truncated coagulation systems, and moment estimates with tail control.

## Sources

- M. Escobedo, S. Mischler and B. Perthame, *Gelation in coagulation and fragmentation models*, Communications in Mathematical Physics 231 (2002), no. 1, 157–188, doi:10.1007/s00220-002-0680-9.
- I. Jeon, *Existence of gelling solutions for coagulation-fragmentation equations*, Communications in Mathematical Physics 194 (1998), no. 3, 541–567, doi:10.1007/s002200050368.
- J. M. Ball and J. Carr, *The discrete coagulation-fragmentation equations: existence, uniqueness, and density conservation*, Journal of Statistical Physics 61 (1990), 203–234, doi:10.1007/bf01013961 (density conservation for $K(i,j)\le C(i+j)$).
- J. B. McLeod, *On an infinite set of non-linear differential equations*, The Quarterly Journal of Mathematics 13 (1962), no. 1, 119–128, doi:10.1093/qmath/13.1.119.
