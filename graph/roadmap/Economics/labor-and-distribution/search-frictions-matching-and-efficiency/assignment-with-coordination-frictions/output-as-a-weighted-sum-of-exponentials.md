
# Aggregate output as a weighted sum of exponentials of the queues

In the [assignment economy with coordination frictions](assignment-economy-with-coordination-frictions.md), for every array $q$ of nonnegative queues,

$$Y(q) = \sum_{n=1}^{N} \nu_n \Bigl[ x_{M,n} - \sum_{m=1}^{M} e^{-Q_{m,n}} \bigl( x_{m,n} - x_{m-1,n} \bigr) \Bigr],$$

and

$$\frac{\partial Y}{\partial q_{m,n}}(q) = \nu_n \Bigl[ e^{-Q_{m,n}}\, x_{m,n} - \sum_{m'=1}^{m-1} e^{-Q_{m'+1,n}} \bigl(1 - e^{-q_{m',n}}\bigr)\, x_{m',n} \Bigr].$$

In particular $\partial Y / \partial q_{m,n}$ is $\nu_n$ times the marginal product in the complementary slackness conditions, and it is nonnegative.

## Depends on

- [Assignment economy with coordination frictions](assignment-economy-with-coordination-frictions.md)

## Proof depends on

None: the regrouped output identity and marginal product follow from summation by parts and differentiation of the exponential (see the source's proof of Proposition 3 and condition (6)).

## Sources
- R. Shimer, "The assignment of workers to jobs in an economy with coordination frictions", *Journal of Political Economy* 113(5):996–1025, 2005, <https://doi.org/10.1086/444551> (version read: the typeset journal article on the author's site, <https://home.uchicago.edu/~shimer/wp/published/assignment.pdf>): the regrouped output formula in the proof of Proposition 3 (Appendix) and the first-order condition (6) of Section III.
