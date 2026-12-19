# Wrong deployment after cyclic exploration

Take a stochastic bandit with $k\ge1$ arms,
whose centered rewards are $1$-sub-Gaussian. For a budget $n\ge k$, pull the arms in cyclic order
for $n$ rounds and use the empirical means in the observed history to recommend the least
empirical maximizer $J$. With $\mu_i$ the arm means and $\Delta_i=\max_j\mu_j-\mu_i$, under the
canonical law of this policy the probability of deploying a strictly suboptimal arm satisfies

$$\Pr(\Delta_J>0)\le\sum_{i:\Delta_i>0}\exp(-\lfloor n/k\rfloor\Delta_i^2/4).$$

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, DOI 10.1017/9781108571401, [authors' online edition](https://tor-lattimore.com/downloads/book/book.pdf), §33.3 (p. 413), for the policy of Algorithm 20 (p. 404).
