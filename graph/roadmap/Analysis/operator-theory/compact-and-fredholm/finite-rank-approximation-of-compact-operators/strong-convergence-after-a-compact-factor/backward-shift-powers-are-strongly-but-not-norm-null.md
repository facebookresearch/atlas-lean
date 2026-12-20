# Backward shift powers converge strongly but not in norm

On $\ell^2(\mathbb N;\mathbb C)$ let $B$ be the backward shift, $(Bx)_j=x_{j+1}$, with the first coordinate indexed by $1$. The powers $B^n$ converge strongly to zero: for each square-summable sequence $x$, $\|B^n x\|_2\to0$. Yet $\|B^n\|=1$ for every positive integer $n$, so the convergence is not in operator norm.

## Depends on

- [The sequence space $\ell^2(\mathbb{N}, \mathbb{K})$](../../../integral-and-multiplication/ces-ro-operator/cesaro-space.md): take complex scalars and label the first coordinate by $1$.
- [Backward shift](../../../shift-toeplitz-hankel/unilateral-shift/backward-clm.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Pointwise action of a power of the backward shift](../../../shift-toeplitz-hankel/unilateral-shift/backward-clm-pow-apply.md): with the book’s indexing, $B^n e_{n+1}=e_1$, so the operator norm is at least one.
- [Powers of the backward shift do not increase norms](../../../shift-toeplitz-hankel/rolewicz-backward-shifts/norm-backward-shift-clm-pow-apply-le.md): this gives the matching upper bound of one.
- [Truncations of an $\ell^p$ vector converge to it](../../../../banach-spaces/sequence-spaces/compactness-in-p/tendsto-lp-trunc.md): at $p=2$, the norm of the discarded tail is $\|B^n x\|_2$, and tends to zero for each fixed $x$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=69), 2nd ed., AMS Graduate Studies in Mathematics 157, §1.6, p. 57, example, (1.52)–(1.53); §6.2, p. 163, left-shift example after Lemma 6.9.
