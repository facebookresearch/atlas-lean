# Opposite products and adjoint limits of shift powers

On $\ell^2(\mathbb N;\mathbb C)$ let $S(x_0,x_1,\ldots)=(0,x_0,x_1,\ldots)$ and $B=S^*$. As $n\to\infty$, $B^n$ tends strongly to zero, although $\|B^n\|=1$. Its adjoint $S^n$ tends weakly to zero but not strongly. The products have different limits: $S^nB^n$ tends strongly to zero, whereas $B^nS^n=I$ for every $n$ and does not even tend weakly to zero.

## Depends on

- [The unilateral shift operator](../unilateral-shift/shift-clm.md)
- [Backward shift](../unilateral-shift/backward-clm.md)
- [Strong operator convergence characterized by weak operator convergence](../../bounded-operators/tendsto-apply-iff-tendsto-inner-and-tend.md)

## Proof depends on

- [Pointwise action of a power of the backward shift](../unilateral-shift/backward-clm-pow-apply.md): the squared norm $\|B^nx\|^2=\sum_{j\ge n}|x_j|^2$ tends to zero for each fixed $x$, whereas the moving unit vector $e_n$ has image $e_0$. These two tests distinguish strong convergence from norm convergence.
- [Pointwise action of a power of the unilateral shift](../unilateral-shift/shift-clm-pow-apply.md): the vector $S^nB^nx$ is the original sequence with its first $n$ coordinates set to zero. Its norm is again the tail norm.
- [Adjoint of the unilateral shift](../unilateral-shift/adjoint-shift-clm.md): pairing $S^nx$ with a fixed $y$ places $B^n$ on $y$, whose norm tends to zero.
- [The unilateral shift preserves norms](../unilateral-shift/norm-shift-clm-apply.md): the right shift preserves each vector norm, so no nonzero fixed vector can converge to zero after repeated right shifts.
- [Backward shift power is a left inverse of the shift power](../unilateral-shift/backward-clm-pow-comp-shift-clm-pow.md): the opposite product fixes every unit vector, so at that vector its diagonal matrix coefficient stays one.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=69), 2nd ed., AMS Graduate Studies in Mathematics 157, §1.6, examples (1.52)–(1.53) on p. 57 and the example immediately after Lemma 1.15 on p. 58. Coordinates here are indexed starting at zero rather than one.
