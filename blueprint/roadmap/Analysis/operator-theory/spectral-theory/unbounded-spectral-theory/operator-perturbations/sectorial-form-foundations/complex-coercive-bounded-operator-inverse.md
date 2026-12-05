# A coercive bounded Hilbert operator is invertible

Let B be bounded complex-linear on a complex Hilbert space V. If Re⟨u,Bu⟩≥c||u||² for every u, with c>0, then B is a bounded isomorphism and ||B^-1||≤1/c. The zero-space case is included.

## Proof sketch

Cauchy–Schwarz gives ||Bu||≥c||u||, so B is injective with closed range by completeness. A vector w perpendicular to that range satisfies ⟨w,Bw⟩=0, hence coercivity forces w=0. The range is therefore both dense and closed. The same lower bound proves the inverse estimate. The double-orthogonal-closure theorem makes an orthogonal complement of zero equivalent to dense range; the already closed range is therefore all V.

## Depends on

- [Real and complex Hilbert spaces](../../../../../hilbert-spaces/hilbert-space.md)
- [Bounded linear operators between normed spaces](../../../../bounded-operators/norms-and-operator-topologies/bounded-linear-operator.md)

## Proof depends on

- [Double orthogonal complement is the closed linear subspace](../../../../../hilbert-spaces/inner-product-spaces-and-their-completions/double-orthogonal-complement-closure.md)

## Sources

- Tosio Kato, Perturbation Theory for Linear Operators, corrected second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), VI first-representation proof after (2.3), printed p. 323; explicit complex coercivity proof.
