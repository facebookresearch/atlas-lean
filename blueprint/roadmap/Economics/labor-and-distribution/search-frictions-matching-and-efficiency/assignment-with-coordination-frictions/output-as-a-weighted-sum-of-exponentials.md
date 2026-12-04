
# Aggregate output as a weighted sum of exponentials of the queues

In the [assignment economy with coordination frictions](assignment-economy-with-coordination-frictions.md), for every $q \in \mathbb R^{M \times N}$,

$$Y(q) = \sum_{n=1}^{N} \nu_n \Bigl[ x_{M,n} - \sum_{m=1}^{M} e^{-Q_{m,n}} \bigl( x_{m,n} - x_{m-1,n} \bigr) \Bigr],$$

and $Y$ is differentiable on $\mathbb R^{M \times N}$ with

$$\frac{\partial Y}{\partial q_{m,n}}(q) = \nu_n \sum_{m'=1}^{m} e^{-Q_{m',n}} \bigl( x_{m',n} - x_{m'-1,n} \bigr) = \nu_n \Bigl[ e^{-Q_{m,n}}\, x_{m,n} - \sum_{m'=1}^{m-1} e^{-Q_{m'+1,n}} \bigl(1 - e^{-q_{m',n}}\bigr)\, x_{m',n} \Bigr].$$

In particular $\partial Y / \partial q_{m,n}$ is $\nu_n$ times the marginal product in the complementary slackness conditions, and it is nonnegative.

## Depends on

- [Assignment economy with coordination frictions](assignment-economy-with-coordination-frictions.md)

## Proof depends on

The proof is summation by parts and the derivative $\frac{d}{dt} e^{-t} = -e^{-t}$; it cites no other page. Fix $n$ and drop it from the notation. Since $Q_m = q_m + Q_{m+1}$, each hiring probability telescopes: $e^{-Q_{m+1}}(1 - e^{-q_m}) = e^{-Q_{m+1}} - e^{-Q_m}$. Hence

$$\sum_{m=1}^{M} (e^{-Q_{m+1}} - e^{-Q_m}) x_m = \sum_{m=2}^{M+1} e^{-Q_m} x_{m-1} - \sum_{m=1}^{M} e^{-Q_m} x_m,$$

and with $e^{-Q_{M+1}} = 1$ and $x_0 = 0$ this equals $x_M - \sum_{m=1}^{M} e^{-Q_m}(x_m - x_{m-1})$, which gives the first formula after multiplying by $\nu_n$ and summing over $n$. For the derivative, $Q_{m',n}$ depends on $q_{m,n}$ only when $m' \le m$, with $\partial Q_{m',n} / \partial q_{m,n} = 1$, and no term depends on $q_{m,n'}$ for $n' \ne n$; differentiating the first formula gives the first expression. Summing it by parts in the same way,

$$\sum_{m'=1}^{m} e^{-Q_{m'}} (x_{m'} - x_{m'-1}) = e^{-Q_m} x_m - \sum_{m'=1}^{m-1} x_{m'} (e^{-Q_{m'+1}} - e^{-Q_{m'}}),$$

and $e^{-Q_{m'+1}} - e^{-Q_{m'}} = e^{-Q_{m'+1}}(1 - e^{-q_{m'}})$ gives the second expression. Every term of the first expression is nonnegative because $x$ is increasing in the worker's type.

## Sources
- R. Shimer, "The assignment of workers to jobs in an economy with coordination frictions", *Journal of Political Economy* 113(5):996–1025, 2005, <https://doi.org/10.1086/444551> (version read: the typeset journal article on the author's site, <https://home.uchicago.edu/~shimer/wp/published/assignment.pdf>): the regrouped output formula in the proof of Proposition 3 (Appendix) and the first-order condition (6) of Section III.
