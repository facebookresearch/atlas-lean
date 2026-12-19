# Perturbation bound for the sum returned by Kahan summation

Consider Goldberg's Theorem 8 in the binary setting of the linked algorithm. Take $N\ge1$ binary floating-point inputs $x_1,\ldots,x_N$ at precision $p\ge1$ with unit roundoff $\varepsilon=2^{-p}$. Round each addition and subtraction to nearest, ties to even, with no overflow or underflow. This requires the result of exact rounding, not just subtraction with one guard digit.

Write $s_N$ for the running sum returned by Kahan's algorithm and $c_N$ for its final correction. The target is Goldberg's claim for $s_N$, not for $s_N-c_N$:

$$s_N=\sum_{j=1}^N x_j(1+\delta_j)+r,\qquad
|\delta_j|\le 2\varepsilon,\qquad
r=O(N\varepsilon^2)\sum_{j=1}^N |x_j|.$$

Here the $\delta_j$ are real perturbations of the inputs. The per-input form in Higham (3.10) writes $s_N=\sum_{j=1}^N x_j(1+\rho_j)$ with $|\rho_j|\le 2\varepsilon+O(N\varepsilon^2)$. For $N=1$ the algorithm returns $x_1$ without an addition.

## Expansion

- Give an explicit coefficient $C(N,\varepsilon)$ in $|r|\le C(N,\varepsilon)\sum_j|x_j|$ and specify the range of $N\varepsilon$ for which it holds.
- Track the error of every operation through the recurrence of the algorithm, including the final rounding that produces $s_N$, and bound all orders from the second onward. Keep the returned value $s_N$ apart from the corrected value $s_N-c_N$: a bound for $s_N-c_N$ alone does not give the claim for $s_N$.
- State the recurrences first, as their own pages, from a settled source. Hallman and Ipsen's manuscript, §4.1, (4.2)–(4.6), gives exact recurrences for the forward and child errors, and its Remark 4.3 singles out the final rounding; the manuscript is an unrefereed version.

## Depends on

- [Binary floating-point numbers](../../floating-point-rounding/is-float.md)
- [Round to nearest, ties to even](../../floating-point-rounding/fl.md)
- [Unit Roundoff](../rounded-summation-error-bound/unit-roundoff.md)
- [Kahan's compensated summation algorithm](kahan-summation-algorithm.md)

## Proof depends on

- [The relative error bound](../../floating-point-rounding/abs-fl-sub-le.md)
- [Relative errors of the operations in Kahan's compensated summation](relative-errors-in-kahan-summation.md)

## Sources

- D. Goldberg, [*What Every Computer Scientist Should Know About Floating-Point Arithmetic*](https://docs.oracle.com/cd/E19957-01/806-3568/ncg_goldberg.html#1346), edited Sun reprint in the *Numerical Computation Guide*, Appendix D: Theorem 8 under *Optimizers* and its restatement and proof under *Theorem 14 and Theorem 8* for the algorithm and remainder form; *Relative Error and Ulps*, *Exactly Rounded Operations* and *Operations* for the rounding convention and distinction from a single guard digit. The binary format here specializes the survey's setting. Original ACM print, *ACM Computing Surveys* 23(1) (1991), Theorem 8 and following paragraph, p. 34, and Appendix, pp. 45–47 (not read; unverified).
- N. J. Higham, [*The accuracy of floating point summation*](https://nhigham.com/wp-content/uploads/2023/10/high93s.pdf), *SIAM Journal on Scientific Computing* 14 (1993), §3, p. 791, (3.10) for the per-input form, with the opposite sign convention for the correction.
- E. Hallman and I. C. F. Ipsen, *Precision-aware deterministic and probabilistic error bounds for floating point summation*, [authors' manuscript, arXiv:2203.15928v1](https://arxiv.org/pdf/2203.15928v1), §4, Algorithm 4.1 and (4.1) for the returned value and §4.2, Remark 4.3 for the role of its final rounding. [Journal edition](https://doi.org/10.1007/s00211-023-01370-y), *Numerische Mathematik* 155 (2023), 83–119 (not read; unverified).
