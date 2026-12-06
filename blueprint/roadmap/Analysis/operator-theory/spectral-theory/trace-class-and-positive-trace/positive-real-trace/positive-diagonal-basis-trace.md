# Trace of a positive diagonal real-Hilbert operator

Let $H$ be a real Hilbert space with orthonormal basis $(e_j)_{j\ge1}$.
Let $A:H\to H$ be bounded and positive, with
$Ae_j=a_je_j$ and $a_j\ge0$. Then

$$
\operatorname{tr}_+(A)=\sum_{j\ge1}a_j,
$$

where the right side is an extended nonnegative sum. If the sum is finite, $A$ is
positive trace class and $\operatorname{tr}A=\sum_{j\ge1}a_j$. The statement also
applies to diagonal tails and to a tail whose coefficients are all zero.

## Depends on

- [Positive trace and trace class](positive-real-hilbert-trace.md)

## Proof depends on

- [Bounded diagonal operators](../../../integral-and-multiplication/diagonal-operators/diagonal-operator.md)
- [Series formula for a diagonal operator](../../../integral-and-multiplication/diagonal-operators/diagonal-operator-eq-tsum.md)
- [Finite Bessel inequality](../../../../hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/finite-bessel-inequality.md)

## Proof sketch

The coefficients are bounded by $\|A\|$. Continuity and the Hilbert-basis expansion
identify $A$ with the bounded diagonal operator with coefficients $a_j$, so

$$
\langle Av,v\rangle=\sum_{j\ge1}a_j\langle v,e_j\rangle^2.
$$

For any finite orthonormal family $v_1,\ldots,v_m$, interchange the nonnegative
sums and apply finite Bessel inequality to each $e_j$:

$$
\sum_{i=1}^{m}\langle Av_i,v_i\rangle
=\sum_{j\ge1}a_j\sum_{i=1}^{m}\langle v_i,e_j\rangle^2
\le\sum_{j\ge1}a_j.
$$

Thus the defining supremum is at most the eigenvalue sum. The orthonormal families
$e_1,\ldots,e_N$ give the reverse inequality after taking the supremum over $N$.
The argument includes infinite sums and zero coefficients.

## Sources

- Martin Hairer, *An Introduction to Stochastic PDEs*, lecture notes dated July 4,
  2023, [arXiv:0907.4178v2](https://arxiv.org/pdf/0907.4178v2), Gaussian Measure
  Theory, Proposition 4.17 and its proof, printed p. 23: the real-Hilbert
  positive diagonal operator, its nonnegative eigenvalues, and the basis-trace
  formula. The finite-orthonormal comparison for the intrinsic trace is the
  explicit Bessel argument above.
- The mathlib Community, *mathlib4* at revision
  fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
  [Orthonormal.sum_inner_products_le](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Orthonormal.lean#L441):
  finite Bessel inequality and its finite-projection proof.
