# Every type(B) eigenvalue germ continues along the whole real interval

Let $I$ be a nonempty open real interval contained in a connected open set $U\subset\mathbb C$. Let $q_z$ be a type(a) form family on a nonzero complex Hilbert space $H$, Hermitian for real $z\in I$, and let $A(z)$ be its associated type(B) family. Suppose $A(z_*)$ has compact resolvent at some $z_*\in U$. Fix $t_0\in I$ and a holomorphic scalar germ at $t_0$ which is an eigenvalue of $A(x)$ for real $x$ near $t_0$. The germ extends uniquely to a real-analytic function $\lambda:I\to\mathbb R$ with $\lambda(x)\in\sigma(A(x))$ for all $x\in I$. At each real point it is the restriction of a holomorphic eigenvalue germ for complex parameters. The initial datum is a germ, not merely the value at a crossing.

## Proof sketch

Compact resolvent persists on $U$, and the Hilbert-space operators are self-adjoint and semibounded on $I$. Glue compatible germs along the real interval by uniqueness. A local scalar branch coincides with a local Rellich eigenvalue by spectral separation and the identity principle, so it has a local form-holomorphic normalized eigenvector. Suppose a maximal real continuation had an endpoint $b\in I$. Choose a compact real interval $J\subset I$ containing $b$ and a point $a$ on the branch on the approaching side. The shifted energy constants of $J$ apply uniformly. For every compact segment from $a$ to $x$ before the endpoint, subdivide it into finitely many segments lying in the local eigenpair neighborhoods. Apply the relative-growth and exponential comparisons on those segments, identifying the reference form norms by equivalence. Multiplying the comparison factors gives $\lambda(x)+c\le e^{C|x-a|}(\lambda(a)+c)$, while $\lambda(x)+c\ge1$. This bounds the branch at $b$ without assuming a global eigenvector. The bounded-endpoint extension contradicts maximality. The proof applies at either endpoint.

## Depends on

- [Associated operator families of type(B)](../form-holomorphic-families/holomorphic-operator-family-type-b.md)

## Proof depends on

- [A semibounded self-adjoint operator with compact resolvent has a complete eigenspace decomposition](compact-resolvent-eigenspace-decomposition.md)
- [Compact resolvent is constant in a type(B) family](../form-perturbation-applications/type-b-compact-resolvent-constancy.md)
- [A bounded type(B) eigenvalue branch extends across an interior real endpoint](type-b-bounded-eigenbranch-endpoint-extension.md)
- [Self-adjoint representation of a closed semibounded form](../../self-adjoint-perturbation/semibounded-form-representation.md)
- [Finite type(B) spectral clusters have form-valued analytic eigenframes](type-b-form-valued-rellich-eigenpairs.md)
- [The Riesz projection separates the operator spectra](../riesz-projections-and-eigenvalue-variation/riesz-spectral-decomposition.md)
- [A compact real parameter interval admits uniform shifted form-energy control](compact-parameter-form-energy-control.md)
- [Type(B) form-holomorphic eigenbranches satisfy a uniform relative growth bound](type-b-relative-eigenvalue-growth.md)
- [Type(B) eigenvalues obey a two-sided shifted exponential estimate](type-b-eigenvalue-exponential-growth.md)
- [Form norms on a common closed domain are equivalent](../form-holomorphic-families/common-form-norm-equivalence.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)

## Sources

- Tosio Kato, [Perturbation Theory for Linear Operators](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), corrected second edition, Springer, 1995 reprint, VII §3.5, p.392, and VII Remark 4.22, p.408. The compact-resolvent input is VII Theorem 4.3, p.396, whose proof uses VI Theorem 3.4 in place of IV Theorem 3.17. The growth input is VII Theorem 4.21 and (4.54)–(4.57), pp.407–408.
