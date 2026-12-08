# The posterior predictive distribution

Let $\pi$ be a prior probability on a standard Borel parameter space $\Theta$, let $P_\theta$ and $Q_\theta$ be Markov kernels from $\Theta$ to standard Borel observation spaces, and let $(\theta, X, Y)$ have the law $\pi(d\theta)P_\theta(dx)Q_\theta(dy)$, so that $X$ and $Y$ are conditionally independent given $\theta$. Let $\pi(d\theta \mid x)$ be a regular version of the posterior. Then $B \mapsto \int Q_\theta(B)\,\pi(d\theta \mid x)$ is a version of the conditional law of $Y$ given $X = x$: the equality holds for almost every $x$ under the marginal law of $X$, not for every $x$.

## Depends on

- [Regular conditional distribution (kernel form)](../foundations/regular-conditional-distributions/is-regular-conditional-distribution.md)

## Proof depends on

- [Existence of regular conditional distributions (kernel form)](../foundations/regular-conditional-distributions/exists-regular-conditional-distribution.md)

## Expansion

Separate the construction from the comparison of versions:

**Construct the predictive kernel.** Write $\Pi_x=\pi(d\theta\mid x)$ for the chosen posterior kernel and $\mu_X$ for the marginal law of $X$. Compose the posterior kernel from the observation space to $\Theta$ with the future-observation kernel from $\Theta$ to the space of $Y$. Check that each measurable $B$ gives a measurable function of $x$ and that for every $x$ the evaluations in $B$ form a probability measure. To verify the conditional-law identity, use the disintegration of the law of $(X,\theta)$ and the given joint law to establish, for every measurable observation set $A$ and future-observation set $B$,

$$
\int_A\int_\Theta Q_\theta(B)\,\Pi_x(d\theta)\,\mu_X(dx)
= \int_\Theta P_\theta(A)Q_\theta(B)\,\pi(d\theta).
$$

The right-hand side is the joint model's probability of $X\in A$ and $Y\in B$. This is a proof obligation for the general model, not a density calculation.

**Compare two given versions.** Once both kernels satisfy the defining conditional-law identity, compare their evaluations on a countable generating $\pi$-system for the standard Borel future space, containing that whole space and closed under finite intersections. For each test set, use the defining identity to obtain agreement outside a $\mu_X$-null set. Remove the countable union of these exceptional sets, then apply uniqueness of probability measures on the generating class at each remaining $x$. The comparison needs one exceptional set for equality as measures and gives no pointwise guarantee at null observations.

The existence theorem above is useful for choosing a posterior or a comparator when one has not been supplied. In either application the conditioning variable is $X$; the target is $\Theta$ for the posterior and the space of $Y$ for the comparator. Existence is not a step in comparing two given versions.

**Unverified:** The general Markov-kernel mixture formula still needs a directly settling source, and the common-null-set comparison still needs a graph provider for uniqueness of the conditional law as a measure. The references below support the classical formula and a tool for the proposed proof, respectively, not the combined general result.

## Sources

- A. Gelman, J. B. Carlin, H. S. Stern, D. B. Dunson, A. Vehtari and D. B. Rubin, [*Bayesian Data Analysis*](https://sites.stat.columbia.edu/gelman/book/BDA3.pdf), 3rd ed., CRC Press, 2013, corrected electronic edition of 20 February 2025, §1.3, printed p. 7, equation (1.4) and the paragraph following it. This gives the classical posterior predictive density or mass formula and the conditional-independence argument for it.
- A. Rinaldo, *Advanced Probability*, Carnegie Mellon University, Spring 2020, Lecture 9, §4.2, Proposition 28, p. 10, for integrating a measurable test function against a regular conditional distribution; not for the general mixture or uniqueness claim.
