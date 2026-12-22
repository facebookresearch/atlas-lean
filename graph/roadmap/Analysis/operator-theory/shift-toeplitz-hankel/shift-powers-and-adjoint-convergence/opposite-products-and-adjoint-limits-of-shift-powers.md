# Opposite products and adjoint limits of shift powers

On $\ell^2(\mathbb N;\mathbb C)$ let $S(x_0,x_1,\ldots)=(0,x_0,x_1,\ldots)$ and $B=S^*$. For the strongly null backward powers $B^n$, the adjoints $(B^n)^*=S^n$ tend weakly to zero but not strongly. The product $S^nB^n$ tends strongly to zero; the opposite product $B^nS^n=I$ does not even tend weakly to zero.

## Depends on

- [The unilateral shift operator](../unilateral-shift/shift-clm.md)
- [Backward shift](../unilateral-shift/backward-clm.md)
- [Strong convergence of bounded operators](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-extension-and-operator-convergence/strong-convergence-of-operators.md)

## Proof depends on

- [Backward shift powers converge strongly but not in norm](../../compact-and-fredholm/finite-rank-approximation-of-compact-operators/strong-convergence-after-a-compact-factor/backward-shift-powers-are-strongly-but-not-norm-null.md): $B^nx\to0$ for every $x$. This is the input for the adjoint and product limits (that page indexes coordinates from one, this page from zero; the limit is the same).
- [Pointwise action of a power of the backward shift](../unilateral-shift/backward-clm-pow-apply.md): for each fixed $x$, $\|B^nx\|^2=\sum_{j\ge n}|x_j|^2$, the tail norm.
- [Pointwise action of a power of the unilateral shift](../unilateral-shift/shift-clm-pow-apply.md): the vector $S^nB^nx$ is the original sequence with its first $n$ coordinates set to zero. Its norm is again the tail norm.
- [Adjoint of the unilateral shift](../unilateral-shift/adjoint-shift-clm.md): pairing $S^nx$ with a fixed $y$ places $B^n$ on $y$, whose norm tends to zero.
- [The unilateral shift preserves norms](../unilateral-shift/norm-shift-clm-apply.md): the right shift preserves each vector norm, so no nonzero fixed vector can converge to zero after repeated right shifts.
- [Backward shift power is a left inverse of the shift power](../unilateral-shift/backward-clm-pow-comp-shift-clm-pow.md): the opposite product fixes every unit vector, so at that vector its diagonal matrix coefficient stays one.

## Related topics

- [Adjoint limits for strongly convergent normal operators](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-extension-and-operator-convergence/adjoint-limits-for-strongly-convergent-normal-operators.md): the corresponding implication for normal operators.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=69), 2nd ed., AMS Graduate Studies in Mathematics 157, §1.6, examples (1.52)–(1.53) on p. 57 and the example immediately after Lemma 1.15 on p. 58. Coordinates here are indexed starting at zero rather than one.
