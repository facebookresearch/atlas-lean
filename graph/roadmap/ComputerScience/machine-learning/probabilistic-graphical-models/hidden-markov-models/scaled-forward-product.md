# Recovering the forward variables from their scaled values

In a normalized hidden Markov model with finite state set $S$ and finite
observation alphabet $O$, fix an integer $t\ge 0$ and a word
$x_0,\ldots,x_t\in O$. Write $\alpha_t(s)$ for the ordinary forward
variable at state $s$ and $\hat\alpha_t(s)$ for the scaled one. Let $c_u$
be the sum of the weights before normalization at step $u$ of the scaled
recursion. If $c_u>0$ for every $0\le u\le t$, then for each $s\in S$,

$$
\alpha_t(s)=\left(\prod_{u=0}^t c_u\right)\hat\alpha_t(s).
$$

## Depends on

- [Hidden Markov model](hmm.md)
- [Normalized hidden Markov model](../../hidden-markov-and-kalman-laws/observation-likelihood-normalization-for-hidden/normalized.md)
- [Forward variables of a hidden Markov model](forward.md)
- [Scaled forward variables of a hidden Markov model](scaled-forward-variables.md)

## Sources

- C. M. Bishop, [*Pattern Recognition and Machine Learning*](https://www.microsoft.com/en-us/research/wp-content/uploads/2006/01/Bishop-Pattern-Recognition-and-Machine-Learning-2006.pdf#page=648), Springer, 2006, §13.2.4, (13.58)–(13.59).
- M. Stamp, [*A Revealing Introduction to Hidden Markov Models*](https://www.cs.sjsu.edu/~stamp/RUA/HMM.pdf#page=11), San Jose State University, 12 April 2021, §6, pp. 11–12, (13), and §7, step 2, pp. 13–14. The multipliers in (13) are the reciprocals of the divisors $c_u$ here.
