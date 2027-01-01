# Classification errors on unseen atoms

Let $(a_n)$ be a nonincreasing sequence of positive numbers tending to zero with $a_1\le 1/16$. Let $p_1\ge p_2\ge\cdots>0$ sum to one and satisfy the [tail conditions](slow-rate-atom-masses.md): $\sum_{j>k}p_j\ge\max\{8a_k,32k p_{k+1}\}$ for every $k\ge 1$.

Fix $n\ge 1$ and draw $X_1,\ldots,X_n$ independently from the positive integers with masses $p_j$. Independently draw $R$ uniformly on $[0,1)$ and use its binary digits $B_j=b_j(R)$ as labels, starting at $j=1$ and taking the terminating expansion at dyadic rationals. Write $D_n=((X_i,B_{X_i}))_{i=1}^n$ for the training sample and $U_n$ for the positive integers absent from $X_1,\ldots,X_n$.

For any deterministic binary classification rule $g_n$, let $L_n(R)$ be its error probability on a fresh draw with the same labeling, for the given $R$ and training sample:

$$
L_n(R)=\sum_{j\ge 1}p_j\,\mathbf 1\{g_n(j,D_n)\ne B_j\}.
$$

Given $D_n$, the rule errs with probability $1/2$ at each $j\in U_n$. Moreover, almost surely,

$$
\mathbb P\bigl(L_n(R)<2a_n\mid D_n\bigr)
\le \mathbb P\left(\sum_{j\in U_n}p_j B_j<2a_n\,\middle|\,D_n\right)
\le \mathbb P\left(\sum_{j>n}p_j B_j<2a_n\right).
$$

The last probability uses the unconditional distribution of the digits.

## Depends on

- [Atom masses and tail conditions](slow-rate-atom-masses.md)
- [Fractional digits on the half-open unit interval](../../../../NumberTheory/digits-numeration/numeration-automatic/recovering-a-real-number-from-its-fractional-dig/reconstruction-on-the-half-open-unit-interval.md)
- [The law of a uniform random variable](../../../../Probability/distributions/uniform-laws-relative-to-a-reference-measure/the-law-of-a-uniform-random-variable.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Binary learning rule](../../pac-learning/replicable-private-and-universal-learning/learning-rule.md)
- [Prediction error](../../pac-learning/replicable-private-and-universal-learning/prediction-error.md)
- [Conditional expectation given a σ-field](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Independence of the binary digits](uniform-binary-digits.md)
- [Independence of disjoint blocks of σ-algebras](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-bi-sup-of-pairwise-disjoint.md)
- [Independence under coordinatewise measurable maps](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-comp.md)

## Sources

- L. Devroye, L. Györfi and G. Lugosi, [*A Probabilistic Theory of Pattern Recognition*](https://luc.devroye.org/LucDevroye+LaszloGyorfi+GaborLugosi-AProbabilisticTheoryOfPatternRecognition-10.1007_978-1-4612-0711-5-1996.pdf#page=127), Springer (1996), §7.2, proof of Theorem 7.2, pp. 115–116 (error for a fixed labeling and conditional comparison on unseen indices); §7.1, proof of Theorem 7.1, p. 112 (fair label at an unseen index).
