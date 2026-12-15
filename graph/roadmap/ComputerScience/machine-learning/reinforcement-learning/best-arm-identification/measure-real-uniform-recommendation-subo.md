# Probability of a suboptimal fixed-budget recommendation

Suppose each centered arm reward
is $1$-sub-Gaussian and $n\ge k\ge1$. After $n$ cyclic pulls, let $J$ be the least empirical
maximizer, $\mu_i$ the arm means, $\mu_*=\max_i\mu_i$, and $\Delta_i=\mu_*-\mu_i$. Then
$\Pr(\Delta_J>0)\le\sum_{i:\Delta_i>0}\exp(-\lfloor n/k\rfloor\Delta_i^2/4)$.
The probability is under the joint product law of the independent arm stacks, each consisting of
i.i.d. draws from its arm law. Ties between optimal arms are allowed.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, DOI 10.1017/9781108571401, [authors' online edition](https://tor-lattimore.com/downloads/book/book.pdf), §33.3 (p. 413), here stated in the reward-stack model of §4.6 (p. 65) rather than on the history of Algorithm 20 (p. 404).
