# When two closed operators have the same modulus

Let $A,B$ be closed densely defined linear operators on a separable complex Hilbert space $H$. For such an operator $T$ write $|T|=(T^*T)^{1/2}$. The following are equivalent:

1. $D(A)=D(B)$ and $\|Ax\|=\|Bx\|$ for every $x$ in this common domain.
2. $A^*A=B^*B$ as operators, including equality of their composition domains.
3. $|A|=|B|$ as operators.

In particular $A$ is normal, in the sense that $D(A)=D(A^*)$ and $\|Ax\|=\|A^*x\|$ there, if and only if $A^*A=AA^*$, equivalently if and only if $|A|=|A^*|$. Equality of the norms just on the intersection of two possibly different domains is not the first condition.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): the domain of $T^*T$ consists of the vectors $x$ in $D(T)$ with $Tx$ in $D(T^*)$.
- [Polar decomposition of a closed densely defined operator](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/polar-decomposition-of-closed-operators.md): defines $|T|=(T^*T)^{1/2}$ for closed densely defined $T$.

## Proof depends on

- [Representation of a densely defined closed nonnegative form](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/closed-nonnegative-form-representation.md): for either operator $T$ the form $q_T(x,y)=\langle Tx,Ty\rangle$ on $D(T)$ is nonnegative and closed: the form norm is the graph norm of $T$, and the graph of $T$ is a closed subspace of $H \oplus H$. Under condition 1 the two diagonal forms agree, hence so do the full forms: expanding the diagonals at $x+y$ and $x+iy$ recovers the real and imaginary cross terms. With the inner product linear in its second argument these two expansions give $2\operatorname{Re}q_T(x,y)$ and $-2\operatorname{Im}q_T(x,y)$ after subtracting the diagonals at $x,y$.
- [Polar decomposition of a closed densely defined operator](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/polar-decomposition-of-closed-operators.md): the operator associated with $q_T$ is $T^*T$: the form domain is $D(|T|)=D(T)$ and $\||T|x\|=\|Tx\|$, so polarizing gives $q_T(x,y)=\langle |T|x,|T|y\rangle$. Uniqueness in the form representation now gives condition 2 from condition 1. Equal nonnegative operators have the same spectral square root, giving 3. Conversely the domain and norm identities just stated give 1 from 3.
- [Closedness of the adjoint, and the closure as the double adjoint](../../../operator-theory/symmetric-and-closed-unbounded-operators/adjoint-is-closed-and-closure-is-double-adjoint.md): $A^*$ is closed and densely defined and $A^{**}=A$, so applying the three equivalent conditions with $B=A^*$ gives the normality criteria with their full domains.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=94), AMS Graduate Studies in Mathematics 157 (2014). The equivalence using adjoint products and its normality test are posed as an exercise in §2.3, Problem 2.13, printed p. 82, using Problem 2.12 there and Theorem 2.14, pp. 80–81. The formulation using the two moduli for a normal operator is posed as an exercise in §4.3, Problem 4.10, printed p. 139; see (4.30)–(4.31), p. 138.
