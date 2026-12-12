# Weyl sequences can be chosen in an operator core

Let $A_0$ be a densely defined closable linear operator in a separable complex Hilbert space and let $A=\overline{A_0}$. Suppose $z\in\mathbb C$ admits a Weyl sequence for $A$: there are $u_n\in D(A)$ with $\|u_n\|=1$ and $\|(A-zI)u_n\|\to0$. Then there are unit vectors $v_n\in D(A_0)$ with $\|(A_0-zI)v_n\|\to0$. No self-adjointness is assumed, and a Weyl sequence here need not converge weakly to zero.

## Depends on

- [Closable operator and its closure](../../symmetric-and-closed-unbounded-operators/closable-operator-and-closure.md): $A$ agrees with $A_0$ on $D(A_0)$ and its graph is the closure of the restricted graph; ordinary density of $D(A_0)$ in the Hilbert space would not give the required image approximation.

## Proof depends on

- [Graph-norm criterion for closedness, and the closure as the smallest closed extension](../../symmetric-and-closed-unbounded-operators/graph-norm-and-smallest-closed-extension.md): for each $n\ge1$ choose $w_n\in D(A_0)$ with $\|w_n-u_n\|<1/(n+1)$ and $\|A_0w_n-Au_n\|<1/(n+1)$. Then $\|w_n\|\to1$ and each $w_n$ is nonzero. The triangle inequality gives $\|(A_0-zI)w_n\|\le\|(A-zI)u_n\|+(1+|z|)/(n+1)$. Put $v_n=w_n/\|w_n\|$; division by a number tending to one preserves the zero residual limit.

## Related topics

- [Approximate eigenvalue of an operator](is-approximate-eigenvalue.md): the unit residual definition for an everywhere-defined bounded operator.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=101), AMS Graduate Studies in Mathematics 157 (2014), §2.4, Lemma 2.17, p. 86 (Weyl sequence); the replacement by vectors from the original domain of a closable operator is posed as an exercise in Problem 2.23, p. 89. Graph closure is defined in §2.2, p. 72.
