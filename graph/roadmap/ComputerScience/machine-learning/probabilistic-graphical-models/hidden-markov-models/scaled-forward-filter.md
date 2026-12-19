# Scaled forward variables give the filtering distribution

Let $Z_u$ and $X_u$ be the state and observation at time $u$ in a
normalized hidden Markov model with finite state set $S$ and finite
observation alphabet $O$. For an integer $t\ge 0$ and observations
$x_0,\ldots,x_t\in O$, write $E_t$ for the event that $X_u=x_u$ at
every $0\le u\le t$. Use the joint law of the states and observations
through time $t$.

Let $\hat\alpha_t$ be the scaled forward vector for this word. Suppose the
sum $c_u$ of the weights before normalization is positive at every step
$0\le u\le t$. Then $\Pr(E_t)>0$ and $\hat\alpha_t$ is the filtering
distribution: its entries are nonnegative, sum to one and satisfy, for
all $s\in S$,

$$
\hat\alpha_t(s)=\Pr(Z_t=s\mid E_t)
=\frac{\Pr(\{Z_t=s\}\cap E_t)}{\Pr(E_t)}.
$$

## Depends on

- [Hidden Markov model](hmm.md)
- [Normalized hidden Markov model](../../hidden-markov-and-kalman-laws/observation-likelihood-normalization-for-hidden/normalized.md)
- [Joint distribution of a normalized hidden Markov model](../../hidden-markov-and-kalman-laws/joint-law-of-a-normalized-hidden-markov-model/joint-pmf.md)
- [Scaled forward variables of a hidden Markov model](scaled-forward-variables.md)

## Proof depends on

- [The forward variables are path sums](forward-eq.md)
- [Joint weight of a hidden Markov model factors into prior and emission weights](../../hidden-markov-and-kalman-laws/joint-law-of-a-normalized-hidden-markov-model/joint-prob-factor.md)
- [Observation marginal mass as a real number](../../hidden-markov-and-kalman-laws/joint-law-of-a-normalized-hidden-markov-model/obs-marginal-apply-to-real.md)
- [Recovering the forward variables from their scaled values](scaled-forward-product.md)
- [The likelihood is the product of the forward normalizers](scaled-forward-likelihood.md)

## Sources

- M. Stamp, [*A Revealing Introduction to Hidden Markov Models*](https://www.cs.sjsu.edu/~stamp/RUA/HMM.pdf#page=14), San Jose State University, 12 April 2021, §§4.1–4.2, pp. 7–8, for the joint mass (8) and the conditional state probability; §6, (14), p. 12, for normalization; §7, step 4, p. 14, for the final posterior with the observation word ending at $t$.
- C. M. Bishop, [*Pattern Recognition and Machine Learning*](https://www.microsoft.com/en-us/research/wp-content/uploads/2006/01/Bishop-Pattern-Recognition-and-Machine-Learning-2006.pdf#page=647), Springer, 2006, §13.2.1, (13.22), §13.2.2, (13.34), and §13.2.4, (13.55)–(13.59), for discrete observations.
