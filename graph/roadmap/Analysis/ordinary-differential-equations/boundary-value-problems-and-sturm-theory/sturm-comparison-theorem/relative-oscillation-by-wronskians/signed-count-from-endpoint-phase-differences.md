# Weighted number of Wronskian sign flips from endpoint phases

For an ordered pair of nonzero real solutions on $[a,b]$, lift each Prüfer phase continuously in the convention $(u_j,p_j u_j^{\prime})=\rho_j(\sin\theta_j,\cos\theta_j)$. Put $\Delta_{1,0}=\theta_1-\theta_0$. The weighted number of sign flips is the **signed integer**

$$\mathcal F(u_0,u_1)=\left\lceil\frac{\Delta_{1,0}(b)}{\pi}\right\rceil-\left\lfloor\frac{\Delta_{1,0}(a)}{\pi}\right\rfloor-1.$$

Upward crossings of interior multiples of $\pi$ contribute positively and downward crossings negatively; a touch and reversal is not a crossing. The displayed ceiling at the right and floor at the left fix the endpoint convention, including when the Wronskian vanishes at an endpoint. This integer is not the cardinality of the zero set of $W$.

## Depends on

- [Prüfer coordinates of a nonzero solution](../../../../numerical-analysis/discretization-of-differential-equations/numerical-boundary-value-problems/phase-shooting-and-interior-zeros/prufer-radius-and-continuous-phase.md)
- [Mixed Wronskian of two regular Sturm–Liouville solutions](mixed-wronskian-of-two-weighted-equations.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=182), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §5.5, p. 171, (5.98)–(5.99) and its explanation, with floor/ceiling conventions on p. 168.
