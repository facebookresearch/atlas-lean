# The leading global error of a unitary Lie–Trotter product

Let $A,B$ be bounded self-adjoint operators on a nonzero separable complex Hilbert space. Fix $t\in\mathbb R$, let $U(t)=e^{it(A+B)}$, and put $P(h)=e^{ihA}e^{ihB}$ in this order. With $[X,Y]=XY-YX$, one has, in operator norm,

$$
 P(t/n)^n-U(t)=\frac{it}{2n}[A,U(t)]+O(n^{-2})\qquad(n\to\infty).
$$

In particular $n\|P(t/n)^n-U(t)\|\to |t|\,\|[A,U(t)]\|/2$. At a fixed nonzero time the global error is $O(n^{-2})$ exactly when $A$ commutes with $U(t)$; commutation of $A$ with $B$ is not necessary. More precisely, for $T>0$, put $a=\|A\|$ and $M=a+\|B\|$. For every $|t|\le T$ and $n\ge1$, the norm of the remainder after subtracting the displayed commutator term is at most $C_T/n^2$, where $C_T=e^{TM}(TM)^3/3+e^{Ta}(Ta)^2/2$.

## Depends on

- [The unitary exponential of a self-adjoint operator](../../../../operator-theory/spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md): the unitary groups $e^{it(A+B)}$, $e^{ihA}$ and $e^{ihB}$.
- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)

## Proof depends on

- [Telescoping estimate for differences of powers in a normed ring](../norm-pow-sub-pow-le.md): bounds the difference of $n$-th powers of two unitary steps by $n$ times the one-step difference.
- [First-order Taylor remainder bound for the exponential](../norm-exp-sub-one-sub-id-le.md): bounds the exponential after its terms through degree one, used for the conjugating factors.

## Related topics

- [Lie-Trotter step](trotter-step.md): the matrix Lie–Trotter step, in another order and sign convention.
- [Error bound for the r-step Lie–Trotter product](norm-trotter-step-pow-sub-exp-le.md): bounds the full matrix error by the size of the generator commutator, without identifying the leading fixed-time coefficient.
- [Local error of Lie and Strang splitting](../../../../numerical-analysis/discretization-of-differential-equations/operator-splitting/local-error-of-lie-and-strang-splitting.md): gives the local commutator and grid error orders for real matrices.

## Expansion

A good expansion links:

- The third-order local error of the symmetric product in a Banach algebra: $\|e^{hX/2}e^{hY}e^{hX/2}-e^{h(X+Y)}\|\le e^{|h|M}(|h|M)^3/3$ with $M=\|X\|+\|Y\|$.
- The conjugation identity $(e^{hX}e^{hY})^n=e^{hX/2}\,(e^{hX/2}e^{hY}e^{hX/2})^n\,e^{-hX/2}$.
- The first-order expansion of a conjugation: $\|e^{hX/2}Ve^{-hX/2}-V-\tfrac h2[X,V]\|\le e^{|h|\|X\|}(|h|\|X\|)^2\|V\|/2$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=167), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §5.3, Theorem 5.11, (5.28), printed pp. 155–156, for the unitary groups of self-adjoint operators and the ordered product $(e^{itA/n}e^{itB/n})^n$, whose strong limit is $e^{it(A+B)}$.

The main result is derived here.
