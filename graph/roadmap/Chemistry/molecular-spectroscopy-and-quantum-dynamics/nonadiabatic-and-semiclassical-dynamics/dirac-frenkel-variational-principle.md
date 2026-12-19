# Dirac-Frenkel Time-Dependent Variational Principle Theorem

On a manifold of approximate wavefunctions with complex-linear tangent spaces, the Dirac-Frenkel principle is equivalent to the McLachlan and action principles, defines a Hamiltonian flow that conserves energy, and has error bounded by the accumulated tangent-space defect.

Let $\mathcal{H}$ be a complex Hilbert space with inner product $\langle\cdot,\cdot\rangle$ antilinear in the first argument, let $H$ be a bounded self-adjoint operator on $\mathcal{H}$, and let $\hbar>0$. Let $\mathcal{M}\subset\mathcal{H}$ be a smooth (Banach) submanifold whose tangent spaces are complex linear, $iT_u\mathcal{M}=T_u\mathcal{M}$ for all $u\in\mathcal{M}$, and let $P(u)$ be the orthogonal projection onto $T_u\mathcal{M}$. For a $C^1$ curve $u:[0,T]\to\mathcal{M}$ with $\dot u(t)\in T_{u(t)}\mathcal{M}$ the following are equivalent at each $t$:

(a) Dirac-Frenkel: $\langle v,\,i\hbar\dot u-Hu\rangle=0$ for all $v\in T_u\mathcal{M}$;

(b) McLachlan: $\dot u$ minimizes $\|i\hbar w-Hu\|$ over $w\in T_u\mathcal{M}$;

(c) stationarity of the action: $\mathrm{Re}\langle v,\,i\hbar\dot u-Hu\rangle=0$ for all $v\in T_u\mathcal{M}$, the Euler-Lagrange condition of $\int_0^T\langle u,(i\hbar\partial_t-H)u\rangle\,dt$ for variations tangent to $\mathcal{M}$ vanishing at the endpoints;

(d) $i\hbar\dot u=P(u)Hu$.

Moreover, with the symplectic form $\omega_u(\xi,\zeta)=2\hbar\,\mathrm{Im}\langle\xi,\zeta\rangle$ on $T_u\mathcal{M}$, which is nondegenerate, and the energy $\mathcal{E}(u)=\langle u,Hu\rangle$, condition (a) is Hamilton's equation $\omega_u(\dot u,\zeta)=d\mathcal{E}(u)[\zeta]$ for all $\zeta\in T_u\mathcal{M}$. Every solution conserves $\mathcal{E}(u(t))$; if in addition $u\in T_u\mathcal{M}$ for all $u\in\mathcal{M}$, it conserves $\|u(t)\|$. Finally, if $\psi$ solves $i\hbar\dot\psi=H\psi$, then

$$
\|u(t)-\psi(t)\|\le\|u(0)-\psi(0)\|+\frac{1}{\hbar}\int_0^t\bigl\|\bigl(I-P(u(s))\bigr)Hu(s)\bigr\|\,ds,\qquad 0\le t\le T .
$$

## Context

The time-dependent variational principle is the unifying derivation of time-dependent Hartree, Hartree-Fock, Gaussian wavepacket, multiconfiguration and tensor-network methods for molecular quantum dynamics, and it explains their conservation laws and error behavior.

## Depends on

None.

## Proof depends on

None.

## Expansion

Equivalences: (a) implies (c) trivially, and (c) implies (a) by replacing $v$ with $iv\in T_u\mathcal{M}$, which converts the real-part condition into the imaginary-part condition. For (b), complex linearity gives $i\hbar T_u\mathcal{M}=T_u\mathcal{M}$, so the minimizer is the orthogonal projection $i\hbar\dot u=P(u)Hu$, which is (d), and (d) is (a) by definition of the projection. The Hamiltonian form follows from $d\mathcal{E}(u)[\zeta]=2\mathrm{Re}\langle\zeta,Hu\rangle=2\mathrm{Re}\langle\zeta,i\hbar\dot u\rangle=2\hbar\mathrm{Im}\langle\dot u,\zeta\rangle$; nondegeneracy uses $\omega_u(\xi,i\xi)=2\hbar\|\xi\|^2$. Energy conservation follows by taking $\zeta=\dot u$, norm conservation by testing (a) with $v=u$, and the error bound follows from $i\hbar(\dot u-\dot\psi)=H(u-\psi)-(I-P(u))Hu$ and self-adjointness of $H$. Prerequisites include Banach submanifolds of Hilbert spaces, tangent projections, and Gronwall-type differential inequalities for norms.

## Sources

- [C. Lubich, From Quantum to Classical Molecular Dynamics: Reduced Models and Numerical Analysis, EMS Zurich Lectures in Advanced Mathematics (2008), Ch. II](https://doi.org/10.4171/067)
