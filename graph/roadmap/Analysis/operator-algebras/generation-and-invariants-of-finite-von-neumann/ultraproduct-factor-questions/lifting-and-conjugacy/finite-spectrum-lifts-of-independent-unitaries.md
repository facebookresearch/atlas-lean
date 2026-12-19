# Finite-spectrum lifts of independent unitaries

**Corollary (Ma–Wu–Ye, Corollary 3.5, p. 13).** Let $(M,\tau)$ be a type II$_1$ factor and $\omega$ a free ultrafilter on $\mathbb N$. Suppose $u,v\in M^\omega$ are unitaries such that the von Neumann algebras $W^*(u)$ and $W^*(v)$ they generate are orthogonal for the ultrapower trace. Then there are finite-spectrum unitaries $u_n,v_n\in M$ for each $n\ge 1$ with

$$
u=(u_n)_\omega,\qquad v=(v_n)_\omega,\qquad W^*(u_n)\perp_\tau W^*(v_n)\quad(n\ge 1).
$$

Thus the two representatives are independent at every coordinate, in the sense of orthogonality of their generated algebras.

## Depends on

- [Tracial-ultraproduct conventions](../tracial-ultraproduct-conventions.md)
- [Finite-order independence and lifting unitaries](../independence-and-lifting-conventions.md)

## Proof depends on

- [Orthogonal finite-dimensional lifts of amenable subalgebras](orthogonal-finite-dimensional-lifts-of-amenable-subalgebras.md)

## Proof

Apply Theorem 1.1 to the separable abelian algebras $W^*(u)$ and $W^*(v)$. This gives orthogonal finite-dimensional abelian algebras $A_n,B_n$ containing representatives of $u$ and $v$, respectively. If $u=(a_n)_\omega$ with $a_n\in A_n$, the polar partial isometry of $a_n$ extends to a unitary $u_n$ in $A_n$. Then

$$
\lVert u_n-a_n\rVert_{2,\tau}=\lVert 1-|a_n|\rVert_{2,\tau}\le\lVert 1-a_n^*a_n\rVert_{2,\tau},
$$

which tends to zero along $\omega$ because $u$ is unitary. The same construction in $B_n$ yields $v_n$. Finite dimensionality gives finite spectra, and orthogonality of $A_n$ and $B_n$ gives orthogonality of the generated subalgebras at every coordinate (proof of Corollary 3.5, p. 13).

## Sources

- M. Ma, W. Wu and Y. Ye, [Orthogonal lifting and amenability in ultrapowers](https://arxiv.org/abs/2611.29924v1), §3, Corollary 3.5 and its proof, p. 13.
