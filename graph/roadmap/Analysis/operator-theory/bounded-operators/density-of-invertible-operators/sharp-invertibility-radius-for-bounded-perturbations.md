# The sharp radius of invertibility under bounded perturbations

Let $A:D(A)\subset H\to H$ be a closed densely defined bijection on a nonzero complex Hilbert space, with bounded inverse $R=A^{-1}:H\to H$. Among bounded linear perturbations $B:H\to H$, the distance from $0$ to the set for which $A+B$ on $D(A)$ has no bounded everywhere-defined inverse is $1/\|R\|$. More precisely, if $\|B\|\|R\|<1$, then

$$(A+B)^{-1}=R\sum_{n=0}^\infty(-BR)^n,\qquad \|(A+B)^{-1}\|\le \frac{\|R\|}{1-\|B\|\|R\|}.$$

Conversely, every radius larger than $1/\|R\|$ contains a rank-one perturbation making $A+B$ noninjective. In particular the strict inequality cannot in general be replaced by a weak inequality: take $A=I$ and $B=-I$.

## Depends on

- [Bounded linear operator between normed spaces, and its operator norm](../bounded-linear-operator.md): the perturbation acts on all of $H$. Its operator norm is computed in the Hilbert norm, not the graph norm.
- [Closable operator and its closure](../../symmetric-and-closed-unbounded-operators/closable-operator-and-closure.md): $A$ is closed in the sense of its graph; $R$ takes values in $D(A)$. The domain stays $D(A)$ throughout.

## Proof depends on

- [The operator norm is submultiplicative](../operator-norm-submultiplicative.md): write $C=BR$ and $q=\|B\|\|R\|$. When $q<1$, $\|(-C)^n\|\le q^n$. The partial sums therefore have an operator-norm limit $S$: their tails applied to any $h$ are bounded by the corresponding geometric tail times $\|h\|$, and $H$ is complete. The resulting pointwise limit is linear, and the same tail bound gives norm convergence. Multiplication on either side by $I+C$ telescopes, giving $(I+C)S=S(I+C)=I$ and $\|S\|\le(1-q)^{-1}$. On $D(A)$ one has $A+B=(I+C)A$. Thus $RS$ has range in $D(A)$ and is the two-sided inverse. In particular $A=I$ gives the Neumann inverse for $I+B$.
- [The operator norm is approached on the open unit ball](../../../banach-spaces/normed-spaces/operator-norm-is-approached-on-the-open-unit-ball.md): for any $r>1/\|R\|$ choose $\|y\|<1$ with $\|Ry\|>1/r$. Put $x=Ry/\|Ry\|$; this unit vector is in $D(A)$ and $0<\|Ax\|=\|y\|/\|Ry\|<r$.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): take $Bh=-\langle x,h\rangle Ax$, with the inner product linear in the second argument. Cauchy–Schwarz gives $\|B\|\le\|Ax\|$ and evaluation at $h=x$ gives equality. Its range is the line spanned by $Ax$, and $(A+B)x=0$. Letting $r$ decrease to $1/\|R\|$ proves the matching upper bound on the distance without assuming the inverse attains its norm.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=100), AMS Graduate Studies in Mathematics 157 (2014), §2.4. Stability under a bounded perturbation is posed as an exercise in Problem 2.18, printed p. 88. The proof here does not require separability and obtains the sharp radius by constructing rank-one perturbations. For the size of the smallest stretch compare §0.5, Problem 0.31, p. 30.
