# Recovering thermal contacts from one boundary observation time

Consider $N\ge2$ labeled semi-infinite rods. On rod $i$, $x\ge0$ increases away from its contact end, and $c_i u_{i,t}=k_i u_{i,xx}$ with constant $c_i,k_i>0$. The endpoints have no storage. They exchange heat through finite symmetric conductances $g_{ij}=g_{ji}\ge0$ ($g_{ii}=0$) whose positive edges form a connected graph. Writing $b_i(t)=u_i(0,t)$ and $(L b)_i=\sum_j g_{ij}(b_i-b_j)$, the boundary condition is

$$
 k_i u_{i,x}(0+,t)=(L b(t))_i,\qquad t>0.
$$

The endpoint temperatures need **not** agree: the right side is the heat current exported by rod $i$ to the other ends. For initial temperatures $u_i(x,0)=\theta_i$ constant along each rod, take the solution continuous up to initial time and the endpoints, classical in the open rods at positive times, with the indicated right derivatives, and bounded on every finite time strip. It exists and is unique.

At a known $\tau>0$, suppose the **full** response matrix $R$ is observed: $b(\tau)=R\theta$ for every input $\theta\in\mathbb R^N$ (equivalently, for $N$ linearly independent inputs). Let $e_i=\sqrt{k_ic_i}$, $E=\operatorname{diag}(e_i)$, and $B=E^{-1/2}LE^{-1/2}$. Then

$$
 R=E^{-1/2}\Phi_\tau(B)E^{1/2},\qquad \Phi_\tau(s)=e^{\tau s^2}\operatorname{erfc}(s\sqrt\tau),\quad s\ge0.
$$

Here $\Phi_\tau(B)$ applies $\Phi_\tau$ to the eigenvalues of the real symmetric matrix $B$ in an orthonormal eigenbasis.

A real $N\times N$ matrix is such a response exactly when it passes the following tests in order:

1. All entries of $R$ are strictly positive and its rows sum to one. Put $d_i=(R_{1i}/R_{i1})/\sum_j(R_{1j}/R_{j1})$ and $D=\operatorname{diag}(d_i)$.
2. $Y=D^{1/2}RD^{-1/2}$ is symmetric and all its eigenvalues lie in $(0,1]$.
3. Every off-diagonal entry of $C=D^{1/2}\Phi_\tau^{-1}(Y)D^{1/2}$ is nonpositive. Here $\Phi_\tau^{-1}$ is the inverse *scalar function* on $(0,1]$, applied to the eigenvalues, not a matrix reciprocal.

If admissible, the data determine exactly $(E,L)=(\sigma D,\sigma C)$ for arbitrary $\sigma>0$, hence also the labeled graph of nonzero conductances. They do not determine the common scale, any individual diffusivity, or the separate capacities and conductivities.

## Depends on

- [Fundamental solution of the heat equation](../../heat-equation/heat-kernel.md)
- [Kernel of the weighted Laplacian of an arc network connected from a root](../../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/weighted-laplacian-mul-vec-eq-zero-iff-o.md)
- [Complementary error function](../../heat-equation/fick-diffusion/erfc.md)
- [Spectral theorem for normal matrices](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-normal-matrices/exists-unitary-diagonal-of-is-star-norma.md)

## Proof depends on

- [Spectral theorem for normal matrices](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-normal-matrices/exists-unitary-diagonal-of-is-star-norma.md)
- [Tail integral form of the complementary error function](../../heat-equation/fick-diffusion/erfc-tail.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Exponential of a complex square matrix](../../../../complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md)
- [The complementary error function at zero](../../heat-equation/fick-diffusion/erfc-zero.md)

## Expansion

A good expansion links these prerequisites:

- Half-line heat flow with a Robin end $w_y(0,t)=sw(0,t)$, $s\ge0$: the bounded solution with constant initial value one and its end value $e^{s^2t}\operatorname{erfc}(s\sqrt t)$.
- Uniqueness of solutions bounded on finite time strips for the half-line heat equation with a Robin end $w_y(0,t)=sw(0,t)$, $s\ge0$, and zero initial value.
- Orthogonal diagonalization of a real symmetric matrix by a real orthogonal matrix, and functions of a real symmetric matrix applied to its eigenvalues.
- Strict positivity of every entry of $\exp(-rQ)$ for $r>0$, where $Q=E^{-1}L$ with $E$ positive diagonal and $L$ the Laplacian of a connected graph with nonnegative weights.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=28), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §1.4, Example 1.4.5, (1.4.10)–(1.4.12), printed pp. 18–19, for the heat flux law and the heat equation with constant capacity and conductivity.

The main result is derived here.
