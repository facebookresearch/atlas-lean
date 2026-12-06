# Bessel inequality for finite orthonormal sums

Let $\mathbb K$ be a RCLike (real or complex) scalar field and let $E$ be a seminormed
inner-product space over $\mathbb K$. For an orthonormal family
$(v_i)_{i\in I}$, a finite subset $s\subset I$, and $x\in E$,

$$
\sum_{i\in s}\bigl\|\langle v_i,x\rangle\bigr\|^2\le\|x\|^2.
$$

No completeness or countability assumption is imposed. The empty subset is allowed.

## Sources

- The mathlib Community, *mathlib4* at revision
  fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
  [Orthonormal.sum_inner_products_le](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Orthonormal.lean#L441),
  with a RCLike scalar field and a seminormed inner-product space; the proof uses
  the squared norm of the finite orthogonal projection remainder.
