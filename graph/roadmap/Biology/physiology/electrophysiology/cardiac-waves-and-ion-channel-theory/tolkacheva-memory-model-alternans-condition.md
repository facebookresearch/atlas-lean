# Tolkacheva-Schaeffer-Gauthier-Krassowska condition for alternans with memory

When action-potential duration depends on both the preceding diastolic interval and the preceding duration (memory), stability of the 1:1 paced response is set by an eigenvalue combining the dynamic and S1-S2 restitution slopes, so the single-slope criterion can fail.

Let $A_{n+1}=F(D_n,A_n)$ with $F$ of class $C^1$ and periodic pacing $D_n=B-A_n$, and let $(D^*,A^*)$ be a 1:1 fixed point. Put $S_{12}=\partial_DF(D^*,A^*)$ and $F_A=\partial_AF(D^*,A^*)\ne1$, and let the dynamic restitution curve, defined near $D^*$ by $A=F(D,A)$, have slope $S_{\mathrm{dyn}}=S_{12}/(1-F_A)\ne0$.

**Theorem (Tolkacheva, Schaeffer, Gauthier and Krassowska, 2003).** Under the hypotheses above the linearized map at the fixed point has the eigenvalue

$$
\lambda=1-S_{12}-\frac{S_{12}}{S_{\mathrm{dyn}}}=F_A-S_{12},
$$

so the 1:1 response is asymptotically stable if $|\lambda|<1$ and unstable if $|\lambda|>1$; without memory $\lambda=-S_{12}$. If $F$ is $C^3$ and depends smoothly on $B$, and $\lambda$ crosses $-1$ transversally with nonzero cubic flip coefficient, then alternans (a period-2 orbit) bifurcates; with memory this can occur although $S_{\mathrm{dyn}}<1$.

## Depends on

None.

## Proof depends on

- [Period-doubling (flip) bifurcation for scalar maps](../../../../Dynamics/smooth-dynamics/bifurcations-and-chaotic-attractors/period-doubling-flip-bifurcation.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Pacing map in which action-potential duration depends on the previous diastolic interval and the previous duration
2. Linearization at the 1:1 fixed point expressed through measurable restitution slopes
3. Linear stability threshold, and the nonlinear conditions under which crossing the threshold produces alternans by a period-doubling bifurcation

## Sources

- [E. G. Tolkacheva, D. G. Schaeffer, D. J. Gauthier and W. Krassowska, *Condition for alternans and stability of the 1:1 response pattern in a memory model of paced cardiac dynamics*, Phys. Rev. E 67 (2003), 031904](https://doi.org/10.1103/PhysRevE.67.031904)
