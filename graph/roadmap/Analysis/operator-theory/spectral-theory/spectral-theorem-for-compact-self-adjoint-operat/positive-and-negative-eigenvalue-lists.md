# Positive and negative eigenvalue lists of a compact self-adjoint operator

Let $T$ be a compact self-adjoint operator on a complex Hilbert space $H$. Every eigenvalue of $T$ is real, every eigenvalue different from $0$ has finite multiplicity, and for each $\varepsilon>0$ only finitely many eigenvalues have modulus at least $\varepsilon$. So the positive eigenvalues can be listed in decreasing order, each one as often as its multiplicity. Let $p_1(T)\ge p_2(T)\ge\cdots\ge0$ be this list, with zeros appended if it is finite, and let $q_j(T)=p_j(-T)$ for $j\ge1$.

1. Both lists tend to $0$. A number $\lambda>0$ occurs in $(p_j(T))$ exactly $\dim\ker(T-\lambda)$ times, and in $(q_j(T))$ exactly $\dim\ker(T+\lambda)$ times.
2. There are vectors $e_j$, for the $j$ with $p_j(T)>0$, and $f_j$, for the $j$ with $q_j(T)>0$, that form together an orthonormal family with $Te_j=p_j(T)e_j$ and $Tf_j=-q_j(T)f_j$. The vectors orthogonal to all of them are the elements of $\ker T$, and for all $x\in H$

    $$
    Tx=\sum_{p_j(T)>0}p_j(T)\langle e_j,x\rangle e_j-\sum_{q_j(T)>0}q_j(T)\langle f_j,x\rangle f_j .
    $$

The inner product is linear in the second argument. The appended zeros do not count vectors of the kernel.

## Depends on

- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Maximum principle for compact self-adjoint operators](exists-nonzero-eigenvalue-enumeration.md)
- [Spectral theorem for compact self-adjoint operators (range decomposition form)](spectral-theorem-range-decomposition.md), for the orthogonality of eigenspaces
- [Orthogonal decomposition and best approximation along an orthonormal family](../../../hilbert-spaces/separable-hilbert-spaces/orthogonal-decomposition-along-an-orthonormal-family.md)

## Expansion

Compare the two lists with the numbering of the eigenvalues in the cited book.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=172), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §6.2, Theorem 6.6 and (6.6), printed p. 160: background, for the spectral decomposition of a compact self-adjoint operator.

The statement in this form and its proof are derived here.
