# Rounding error analysis

Rounding error analysis bounds the error of an algorithm run in floating point, from the model $\mathrm{fl}(a \mathbin{\mathrm{op}} b) = (a \mathbin{\mathrm{op}} b)(1 + \delta)$, $|\delta| \le u$, of [floating-point rounding](../floating-point-rounding/README.md). Its central notion is backward stability: an algorithm is backward stable if its computed result is the exact result for slightly perturbed data. The error of a backward stable algorithm is then at most its backward error times the [condition number](../../../../LinearAlgebra/matrix-decompositions/perturbation-theory-for-linear-systems/README.md) of the problem.

A sum of $n$ rounded products is accurate to $\gamma_n = nu/(1 - nu)$ relative to $\sum_i |x_i y_i|$, so a floating-point matrix product satisfies $|\mathrm{fl}(AB) - AB| \le \gamma_n |A|\,|B|$ entrywise. The same analysis applied to the Doolittle formulas shows that Gaussian elimination computes the exact LU factors of $A + E$ with $|E| \le \gamma_n |\hat L|\,|\hat U|$: with the two triangular solves, the computed solution of $Ax = b$ solves $(A + F)\hat x = b$ with $|F| \le (3\gamma_n + \gamma_n^2)|\hat L|\,|\hat U|$, so Gaussian elimination is backward stable when $|\hat L|\,|\hat U|$ is not much larger than $A$, which partial pivoting achieves in practice. For Cholesky factorization $|L|\,|L^T|$ is always bounded by the largest diagonal entry of $A$, so no pivoting is needed. The statements follow J. W. Demmel's Math 221 notes, which give the bounds to first order in the machine precision; the exact $\gamma_n$ forms are those of N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM, 2002.
- [Forward error of the floating-point dot product](abs-dot-fl-sub-le.md)
- [Forward error of floating-point matrix multiplication](abs-mat-mul-fl-sub-le.md)
- [Floating-point dot product](dot-fl.md)
- [The constant $\gamma_n$ of rounding error analysis](gamma.md)
- [$\gamma_k$ is nonnegative](gamma-nonneg.md)
- [Growth of $\gamma$ by one rounding](gamma-step.md)
- [One rounding stays within $\gamma_1$](le-gamma-one.md)
- [Floating-point matrix product](mat-mul-fl.md)
- [Two roundings stay within $\gamma_{k+1}$](two-mul-add-sq-le-gamma.md)
- [Factors computed by floating-point Gaussian elimination without pivoting](is-fl-lu.md)
- [Column of a matrix as a sequence](col-seq.md)
- [Floating-point LU of a $1 \times 1$ matrix](is-fl-lu-one-by-one.md)
- [Row of a matrix as a sequence](row-seq.md)
- [Floating-point evaluation of $c - \sum_{k < m} a_k b_k$](sub-dot-fl.md)
- [Backward error of floating-point LU factorization](exists-mul-eq-add-abs-le-gamma.md)
- [No element growth, max form](sum-abs-mul-abs-le-of-diag-le.md)
- [No element growth in Cholesky factorization](sum-abs-mul-abs-le-sqrt-mul-sqrt.md)
- [Rounding error relative to the rounded value](abs-fl-sub-le-gamma-one-mul.md)
- [Error of a floating-point $c - \sum_k a_k b_k$, measured by the result](abs-sub-dot-fl-add-sum-sub-le.md)
- [Monotonicity of $\gamma$](gamma-mono.md)
- [Composition of relative errors](one-add-gamma-mul-le.md)
- [Forward substitution in floating point](is-fl-lower-solve.md)
- [Back substitution in floating point](is-fl-upper-solve.md)
- [Residual bound for one division step](abs-sub-sum-sub-mul-le.md)
- [Backward stability of Gaussian elimination](exists-add-mul-vec-eq-of-is-fl-lu.md)
- [Backward error of floating-point forward substitution](exists-add-mul-vec-eq-of-is-fl-lower-sol.md)
- [Backward error of floating-point back substitution](exists-add-mul-vec-eq-of-is-fl-upper-sol.md)
- [Residuals as componentwise perturbations](exists-perturbation-of-abs-le.md)
- [Vector as a sequence](vec-seq.md)
- [Splitting a sum at its last nonzero term](sum-fin-eq-sum-range-add.md)
- [Backward stability of Gaussian elimination, $\gamma_{3n}$ form](exists-add-mul-vec-eq-of-is-fl-lu-gamma.md)
- [Element growth in Gaussian elimination with partial pivoting](growth-in-gaussian-elimination-with-partial-pivoting.md)
- [$3\gamma_n + \gamma_n^2 \le \gamma_{3n}$](three-mul-gamma-add-sq-le-gamma.md)
- [Certified enclosure for a rounded recursive log-likelihood sum](abs-rsum-sub-sum-le.md)
- [Rounded summation error bound](rounded-summation-error-bound/README.md)

## Forward and backward error

- [Forward error bounded by condition times backward error](forward-error-bounded-by-condition-times-backward-error.md)
- [Forward error, backward error and conditioning interface](forward-error-backward-error-and-conditioning-interface.md)
- [Mixed forward–backward error](mixed-forward-backward-error.md)

## Compensated summation and iterative refinement

- [Mixed-precision iterative refinement: error recursion and limiting accuracy](mixed-precision-iterative-refinement-convergence-contract.md)
- [Exactness of tiny sums with gradual underflow](exactness-of-tiny-sums.md)
- [Relative error of one addition with gradual underflow](relative-error-of-one-addition.md)
- [Accumulation of local errors from an exact first term](summation-from-an-exact-first-term.md)
- [Forward error of recursive summation with gradual underflow](recursive-summation-with-gradual-underflow.md)
- [Forward error of Sum2](sum2-error.md)
- [Forward error of Dot2](dot2-error.md)
- [Forward error of DotK](dotk-error.md)
- [Floating-point summation error bound in any order](floating-point-summation-error-bound-in-any-order.md)
- [Kahan compensated summation](kahan-compensated-summation/README.md)
- [Pairwise (tree) summation and reduction-order contracts](pairwise-summation-and-reduction-order-contracts.md)

Sum2, Dot2 and DotK are the accurate summation and dot-product algorithms of Ogita, Rump and Oishi, each with its exact

error bound, in binary floating-point arithmetic with round-to-nearest, no overflow, and the underflow conventions of the

source. "As if computed in $K$-fold precision" describes the form of these bounds; it does not mean bitwise agreement with

a higher-precision computation.

## Probabilistic error analysis

- [Probabilistic rounding error analysis](probabilistic-rounding-error-analysis/README.md)

## Softmax and log-sum-exp

- [Softmax and log-sum-exp](softmax-and-log-sum-exp/README.md)

## Orthogonal factorizations

- [Orthogonal and Cholesky backward stability](orthogonal-and-cholesky-backward-stability/README.md)

## Related topics

- [Floating-point rounding](../floating-point-rounding/README.md): the rounding model.
- [Perturbation theory for linear systems](../../../../LinearAlgebra/matrix-decompositions/perturbation-theory-for-linear-systems/README.md): condition numbers, which turn backward errors into forward errors.
- [LU decomposition](../../../../LinearAlgebra/matrix-decompositions/lu-decomposition/README.md): the exact factorization.

- [Factors](factors.md)

- [Factor](factor.md)

- [Multiplier](multiplier.md)

- [Pivot Row](pivot-row.md)

- [Pivoted](pivoted.md)

- [Schur](schur.md)

- [Characterization by multiplicative errors](is-independent-rounding-model-iff.md)

- [Errors](errors.md)

- [Bounded](bounded.md)

- [Eval](eval.md)

- [Rounded Sum](rounded-sum.md)

- [Rounded Weight](rounded-weight.md)

- [Neighbors](neighbors.md)

- [Law eq bernoulli](law-eq-bernoulli.md)

- [Law eq dirac of mem](law-eq-dirac-of-mem.md)

- [Probability Up](probability-up.md)

- [Probability Up eq](probability-up-eq.md)

- [Abs sub le](abs-sub-le.md)

- [Abs sub le of normal](abs-sub-le-of-normal.md)

- [One-step stochastic rounding in an unbounded binary format](ae-exists-eq-mul-one-add.md)

- [One-step stochastic rounding in the normal range](ae-exists-eq-mul-one-add-of-normal.md)

- [Relative error at a subnormal midpoint](exists-subnormal-midpoint-neighbors.md)
