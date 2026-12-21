# Domain inclusion for an unbounded Borel function

Let $A$ be self-adjoint and $B$ bounded and commuting with $A$ in the resolvent sense. For a complex Borel function $f:\mathbb R\to\mathbb C$, possibly unbounded, let $\mu_u(E)=\|P_A(E)u\|^2$ be the scalar spectral measure of $u$. The domain of $f(A)$ is the set of $u$ with $\int |f|^2\,d\mu_u<\infty$; its value there is the norm limit of the bounded truncations $f\mathbf 1_{\{|f|\le n\}}$ applied by spectral integration to $u$. Then

$$B D(f(A))\subseteq D(f(A)),\qquad Bf(A)u=f(A)Bu\quad(u\in D(f(A))).$$

Equivalently $Bf(A)\subseteq f(A)B$. This does not assert an equality between everywhere-defined bounded operators.

## Depends on

- [Commutation with a conjugate resolvent pair](commutation-with-a-conjugate-resolvent-pair.md)
- [Borel σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Spectral integration against a projection-valued measure](../../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Finite complex coefficient measure of a PVM](../../spectral-measures-and-integrals/scalar-measure/scalar-measure.md)
- [Projection-valued measures on a Hilbert space](../../spectral-measures-and-integrals/projection-valued-measures.md)

## Proof depends on

- [Bounded Borel functions preserve commutation](bounded-borel-functions-preserve-commutation.md): commute each bounded truncation; convergence on $u$ then gives convergence on $Bu$, and the spectral norm identity shows $\int |f|^2\,d\mu_{Bu}<\infty$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=148), 2nd ed., AMS Graduate Studies in Mathematics 157, §4.2, Lemma 4.5, unbounded clause after (4.24) and last paragraph of the proof, p. 136; §3.1, (3.26)–(3.30), pp. 103–104.
