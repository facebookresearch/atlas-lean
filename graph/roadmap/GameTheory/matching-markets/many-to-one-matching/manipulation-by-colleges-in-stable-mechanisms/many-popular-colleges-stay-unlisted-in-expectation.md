# Many popular colleges stay unlisted in expectation

In a market $\tilde\Gamma^n$ of a regular sequence, with the notation of [stochastic deferred acceptance and unlisted popular colleges](stochastic-deferred-acceptance-and-unlisted-popular-colleges.md), every college with popularity index $c > 4k$ satisfies

$$\mathbb E[Y_c] \ge \frac c2\, e^{-8\bar q n k / c}.$$

## Depends on

- [Stochastic deferred acceptance and unlisted popular colleges](stochastic-deferred-acceptance-and-unlisted-popular-colleges.md)

## Proof depends on

None beyond the statement prerequisite.

The source bounds the probability that a fixed college $c'$ is never drawn. Let $Q^n$ be the total probability of the $k$ most popular colleges. Each of the at most $\bar q n k$ choices made in stochastic deferred acceptance avoids $c'$ with probability at least $1 - p^n_{c'}/(1 - Q^n)$. For $c' > k$, also $p^n_{c'} \le (1 - Q^n)/(c' - k)$. So for $c' > 2k$, using $1 - x \ge e^{-2x}$ on $[0, 1/2]$, the probability is at least $e^{-4\bar q n k / c'}$. Summing over the colleges $c' \ge c/2$ gives the bound.

## Sources

- Fuhito Kojima and Parag A. Pathak, "Incentives and stability in large two-sided matching markets", American Economic Review 99 (2009), 608–627, Appendix B.1.3, Lemma 4 and its proof; read in the published article as posted by MIT Economics and its online appendix on the American Economic Association site. <https://doi.org/10.1257/aer.99.3.608>
