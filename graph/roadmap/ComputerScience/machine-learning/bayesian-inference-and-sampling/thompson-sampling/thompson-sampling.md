# Bernoulli Thompson sampling

The policy on $k \ge 1$ arms whose kernel after a history
$h$ of $t$ rounds is the law of `thompsonWinner` $q$ for $q$ drawn from
$\Pi_h = \bigotimes_i \mathrm{Beta}(1 + s_i(h), 1 + (n_i(h) - s_i(h)))$: starting from independent
$\mathrm{Beta}(1, 1)$ priors, it samples a parameter for every arm independently from its Beta
posterior and plays an arm of largest sample, with a fixed rule among tied arms. A reward equal
to $1$ is a success and every other reward is a failure. The source's extension to rewards in
$[0, 1]$, which tosses a coin with bias equal to the observed reward and updates with the
outcome of the toss, is not modelled.

## Sources

- S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM 64(5), 2017, DOI 10.1145/3088510; corrected author copy http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, §1.2 (pp. A:3–A:4) and Algorithm 1 (p. A:4) (Thompson Sampling using Beta priors for the Bernoulli bandit, and the coin toss for rewards in $[0, 1]$, p. A:4); the source does not specify a rule for ties.
