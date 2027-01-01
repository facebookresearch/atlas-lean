# Smoluchowski coagulation gelation theorem for homogeneous kernels

For the Smoluchowski coagulation equation with a homogeneous kernel of degree $\lambda>1$ in the class of Escobedo, Mischler and Perthame, every weak solution with positive finite mass loses mass in finite time (gelation); for kernels with $K(i,j)\le C(i+j)$ a mass-conserving weak solution exists for positive finite initial mass.

Let $K:\mathbb{N}_{\ge1}^2\to[0,\infty)$ be symmetric. The discrete Smoluchowski coagulation equation for cluster concentrations $c_k(t)\ge0$, $k\ge1$, is

$$\frac{dc_k}{dt}=\frac12\sum_{i+j=k}K(i,j)\,c_ic_j-c_k\sum_{j\ge1}K(k,j)\,c_j,\qquad k\ge1 .$$

Let $M_p(t)=\sum_kk^pc_k(t)$. A *weak solution* on $[0,\infty)$ with initial datum $c(0)$, $0<M_1(0)<\infty$, is a family of continuous $c_k\ge0$ with $M_1(t)\le M_1(0)$ for all $t$, $\sum_jK(k,j)c_j\in L^1_{\mathrm{loc}}$ for every $k$, satisfying the equations in integrated form. Its gelation time is

$$T_{\mathrm{gel}}=\inf\{t\ge0:M_1(t)<M_1(0)\}\in[0,\infty].$$

*Theorem.* (1) (Escobedo–Mischler–Perthame.) For kernels homogeneous of degree $\lambda>1$ in the class treated by Escobedo, Mischler and Perthame, every weak solution with $0<M_1(0)<\infty$ has $T_{\mathrm{gel}}<\infty$; they prove rates of decay of the total mass $M_1(t)$, which imply that gelation always occurs. (2) (Ball–Carr.) Suppose $K(i,j)\le C(i+j)$ for all $i,j$. Then for every $c(0)$ with $0<M_1(0)<\infty$ there is a weak solution with $M_1(t)=M_1(0)$ for all $t\ge0$, so $T_{\mathrm{gel}}=\infty$. Homogeneous kernels of degree $\lambda\le1$ of the form $K(i,j)=i^\lambda+j^\lambda$ or $(ij)^{\lambda/2}$ satisfy this bound. Escobedo, Mischler and Perthame treat the continuous equation $\partial_tf(t,x)=\frac12\int_0^xK(x-y,y)f(t,x-y)f(t,y)\,dy-f(t,x)\int_0^\infty K(x,y)f(t,y)\,dy$ on $x>0$, with $M_1(t)=\int_0^\infty xf(t,x)\,dx$, as well.

For the product kernel $K(i,j)=ij$ ($\lambda=2$), assume positive finite initial mass and $M_2(0)<\infty$. Then $\frac{d}{dt}M_2=M_2^2$ while mass is conserved, so the second moment blows up at $t=1/M_2(0)$; for monodisperse data $c_k(0)=\delta_{k1}$ this gives $T_{\mathrm{gel}}=1$.

## Context

Graduate kinetics and kinetic theory. Gelation models the formation of an infinite cluster (a gel) in polymerization and aerosol coagulation; mass that leaves the finite-size clusters is interpreted as the gel phase. Jeon detected gelation through approximating finite Markov chains and bounded gelation times for various kernels; Escobedo, Mischler and Perthame proved gelation for every weak solution with homogeneous kernels of degree $\lambda>1$ in their stated class by moment estimates.

## Depends on

None.

## Proof depends on

- [Mass conservation in a finite aggregation-breakage model](mass-conservation-in-a-finite-aggregation-breakage-model.md)

## Expansion

(1) Test the weak form with truncated weights $\psi_k=\min(k,A)$ and with concave weights such as $k^{\alpha}$ with $0<\alpha<1$ sufficiently close to $1$ (so that $\alpha+\lambda>2$). Using the growth of the kernel, this yields a time-integrated bound on a superlinear moment which forces the decay of $M_1$. A good expansion copies the exact kernel class and the decay rates of Escobedo, Mischler and Perthame into the statement. (2) Truncate to $k\le N$, where mass is conserved exactly, use $K\le C(i+j)$ to bound the tail flux $\sum_{k>R}kc_k$ uniformly in $N$, and pass to the limit with no loss of mass. A good expansion adds planned pages for weak solutions of infinite ODE systems on sequence spaces, truncated coagulation systems, and moment estimates with tail control.

## Sources

- M. Escobedo, S. Mischler and B. Perthame, *Gelation in coagulation and fragmentation models*, Communications in Mathematical Physics 231 (2002), no. 1, 157–188, doi:10.1007/s00220-002-0680-9.
- I. Jeon, *Existence of gelling solutions for coagulation-fragmentation equations*, Communications in Mathematical Physics 194 (1998), no. 3, 541–567, doi:10.1007/s002200050368.
- J. M. Ball and J. Carr, *The discrete coagulation-fragmentation equations: existence, uniqueness, and density conservation*, Journal of Statistical Physics 61 (1990), 203–234, doi:10.1007/bf01013961 (density conservation for $K(i,j)\le C(i+j)$).
- J. B. McLeod, *On an infinite set of non-linear differential equations*, The Quarterly Journal of Mathematics 13 (1962), no. 1, 119–128, doi:10.1093/qmath/13.1.119.
