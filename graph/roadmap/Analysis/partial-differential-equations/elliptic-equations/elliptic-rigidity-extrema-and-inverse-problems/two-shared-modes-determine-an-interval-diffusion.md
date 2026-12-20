# Two shared modes determine an interval diffusion

On the same interval $[a,b]$ and with the same known continuous weight $r>0$, consider two regular self-adjoint Sturm–Liouville realizations in $L^2(r\,dx)$:

$$Au=r^{-1}[-(pu')'+qu],\qquad Bu=r^{-1}[-(su')'+hu].$$

Here $p,s\in C^1[a,b]$ are strictly positive and $q,h\in C[a,b]$ are real. Each realization imposes a real homogeneous separated condition at each endpoint: the trace $(u(e),u'(e))$ belongs to a prescribed line, complexified for complex functions. The two operators need not initially have the same endpoint lines. This includes Dirichlet, Neumann and Robin conditions. A condition written using the flux must be converted to the stated trace coordinates with that operator's own leading coefficient.

The following are equivalent:

1. Two linearly independent eigenfunction shapes are common to $A$ and $B$. Their eigenvalues need not match, their mode numbers need not be specified, and their normalization does not matter.
2. There are constants $c>0$ and $d\in\mathbb R$ with $s=cp$ and $h=cq+dr$ on $[a,b]$, and the two endpoint lines coincide at **each** end. In particular $D(B)=D(A)$ and $B=cA+dI$ as operators.
3. For some $t,u>0$, the two bounded heat operators $e^{-tA}$ and $e^{-uB}$ commute. In this case they commute for *every* positive pair of times.

Thus observing two common shapes fixes the generator up to its rate and energy origin, not just up to an unknown change of eigenbasis.

## Depends on

- [Regular Sturm–Liouville equation](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/regular-equation.md)
- [Regular Sturm–Liouville operator with separated boundary conditions](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/separated-boundary-operator.md)
- [Spectral theorem for regular Sturm–Liouville problems](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/eigenfunction-basis.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)

## Proof depends on

- [Wronskian](../../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/wronskian.md)
- [Global existence and uniqueness for homogeneous linear ODEs](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md)

## Related topics

- [Recovering a differential expression from an augmented Wronskian](../../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/augmented-wronskian-recovers-the-differential-expression.md): that reconstruction starts from a basis of solutions of one monic equation; here the two common eigenfunctions solve equations at distinct energies.

## Expansion

A good expansion links these prerequisites:

- The zeros of a nontrivial solution of a regular Sturm–Liouville equation are isolated, and its value and derivative never vanish together (initial-value uniqueness; Teschl, Theorem 9.1, printed pp. 218–219).
- The Lagrange identity in differential form, $(p(fg'-f'g))'=(\lambda_f-\lambda_g)rfg$ for eigenfunctions $f,g$ (Teschl, §9.1, printed pp. 217–218).
- The eigenfunctions and the eigenfunction basis of the $L^2(r\,dx)$ realization on its maximal domain agree with those of the $C^2$ operator of the linked separated-boundary page (Teschl, §9.2, Theorem 9.10, printed p. 228).
- A regular realization with real separated conditions is bounded below.
- A self-adjoint operator with an orthonormal basis of eigenvectors, and each bounded Borel function of it, acts diagonally in that basis.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=229), §9.1, (9.1)–(9.5), printed pp. 217–218, for the weighted expression, the maximal domain and the modified Wronskian.

The main result is derived here.
