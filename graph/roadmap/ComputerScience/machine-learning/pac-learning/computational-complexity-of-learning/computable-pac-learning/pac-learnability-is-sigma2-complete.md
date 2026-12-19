# PAC learnability is Σ⁰₂-complete for a computable family

Let $(\mathcal H_j)_{j\in\mathbb N}$ be a computable family of nonempty classes of total computable binary hypotheses on $\mathbb N=\{0,1,\ldots\}$. Write $L=\{j\in\mathbb N:\mathcal H_j\text{ is PAC learnable}\}$. Here PAC learnability is proper and agnostic, with $0$–$1$ loss and arbitrary distributions on the countable discrete space $\mathbb N\times\{0,1\}$. Neither the learner nor its sample-complexity bound is required to be computable.

**Theorem (Schaefer; Sterkenburg).** For every such family, $L$ belongs to $\Sigma^0_2$. For some such family, $L$ is $\Sigma^0_2$-complete under computable many-one reductions: for every $A\subseteq\mathbb N$ in $\Sigma^0_2$, there is a total computable $f:\mathbb N\to\mathbb N$ such that $n\in A$ if and only if $f(n)\in L$.

## Depends on

- [Computable family of binary hypothesis classes](computable-family-of-binary-hypothesis-classes.md)
- [Learners and proper outputs for a general loss](../../agnostic-pac-learning-and-uniform-convergence/learners-and-proper-outputs.md)
- [Agnostic PAC learnability with one learner for all sample sizes](../../agnostic-pac-learning-and-uniform-convergence/agnostic-pac-sample-complexity.md)
- [The arithmetical class $\Sigma_n$](../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

- [Finite-stage normal form for PAC learnability](finite-stage-normal-form-for-pac-learnability.md)
- [Finite c.e. sets encode PAC learnability](finite-ce-sets-encode-pac-learnability.md)

## Expansion

The finite-stage normal form expresses membership in $L$ by an existential dimension bound followed by a universal stage test with a computable predicate. This gives the upper bound. For sharpness, the family constructed from finite initial segments of a list of eventually constant hypotheses has $L=\mathrm{Fin}=\{j:W_j\text{ is finite}\}$, where $(W_j)_{j\in\mathbb N}$ is the standard enumeration of computably enumerable sets.

To see the many-one hardness of $\mathrm{Fin}$ directly, write $n\in A$ as $\exists a\,\forall b\,P(n,a,b)$ with $P$ computable and $a,b$ ranging over $\mathbb N$. Given $n$, enumerate each $k\in\mathbb N$ as soon as counterexamples $b$ to $P(n,a,b)$ have been found for every $a<k$. If there is a least $a_*$ satisfying $\forall b\,P(n,a_*,b)$, the enumerated set is exactly $\{0,\ldots,a_*\}$; if there is no such $a_*$, it is all of $\mathbb N$. Compiling this enumeration with $n$ fixed gives a computable index $f(n)$ with $n\in A$ if and only if $W_{f(n)}$ is finite, hence if and only if $f(n)\in L$ for the constructed family.

## Sources

- Tom F. Sterkenburg, *On characterizations of learnability with computable learners*, COLT 2022, Proceedings of Machine Learning Research 178 (2022), pp. 3365–3379. [arXiv v2](https://arxiv.org/pdf/2202.05041v2), §4.2, Eq. (3), Fact 3 and Proposition 4 (arXiv p. 11). Proposition 4 attributes the completeness result to Schaefer.
