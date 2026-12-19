# Log-likelihood from the scaled forward recursion

Consider a normalized hidden Markov model with finite state and observation
sets. For an integer $t\ge 0$, let $L_t$ be the likelihood of observations
$x_0,\ldots,x_t$. Write $c_u$ for the divisor at step $u$ of the scaled
forward recursion, namely the sum of the weights before normalization.
If $c_u>0$ for every $0\le u\le t$, the natural log-likelihood is

$$
\log L_t=\sum_{u=0}^t\log c_u.
$$

## Depends on

- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)
- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Hidden Markov model](hmm.md)
- [Normalized hidden Markov model](../../hidden-markov-and-kalman-laws/observation-likelihood-normalization-for-hidden/normalized.md)
- [Likelihood of the observations](likelihood.md)
- [Scaled forward variables of a hidden Markov model](scaled-forward-variables.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [The likelihood is the product of the forward normalizers](scaled-forward-likelihood.md)

## Sources

- C. M. Bishop, [*Pattern Recognition and Machine Learning*](https://www.microsoft.com/en-us/research/wp-content/uploads/2006/01/Bishop-Pattern-Recognition-and-Machine-Learning-2006.pdf#page=648), Springer, 2006, §13.2.4, (13.56)–(13.59) and (13.63), for the product $L_t=\prod_{u=0}^t c_u$, with the first observation numbered one rather than zero.
- Mathlib, [Real.log_prod](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean#L407): the logarithm of a finite product of nonzero real factors is the sum of their logarithms.
- M. Stamp, [*A Revealing Introduction to Hidden Markov Models*](https://www.cs.sjsu.edu/~stamp/RUA/HMM.pdf#page=12), San Jose State University, 12 April 2021, §6, pp. 11–12, (15), and §7, step 6, p. 15. Stamp writes the negative sum of the logarithms of the multipliers $1/c_u$.
