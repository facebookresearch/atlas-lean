# Rejection chains rarely return to a less popular college

In a regular sequence of random markets, with the notation of [stochastic deferred acceptance and unlisted popular colleges](stochastic-deferred-acceptance-and-unlisted-popular-colleges.md): for all sufficiently large $n$ and every college with popularity index $c > c^*(n)$,

$$\pi^{B^1_c}_c \le \frac{4\bar q}{\mathbb E[Y_c]} \qquad \text{for every } B^1_c \subseteq \mu(c).$$

## Depends on

- [Stochastic deferred acceptance and unlisted popular colleges](stochastic-deferred-acceptance-and-unlisted-popular-colleges.md)

## Proof depends on

- [Many popular colleges stay unlisted in expectation](many-popular-colleges-stay-unlisted-in-expectation.md)

The source argues round by round. The colleges of $V_c$ have vacancies and are at least as popular as $c$, so each round started by a student of $B^1_c$ ends at a vacancy before reaching $c$ with probability at least $1 - 1/(Y_c - (i - 1) + 1)$. There are at most $\bar q$ rounds, and the expectation bound makes $\mathbb E[Y_c]/2 - (i - 1) + 1 \ge \mathbb E[Y_c]/4$ for large $n$. So the probability of never returning is at least $(1 - 4/\mathbb E[Y_c])^{\bar q}$, and $1 - (1 - x)^y \le yx$ gives the bound.

## Sources

- Fuhito Kojima and Parag A. Pathak, "Incentives and stability in large two-sided matching markets", American Economic Review 99 (2009), 608–627, Appendix B.1.3, Lemma 5 and its proof; read in the published article as posted by MIT Economics and its online appendix on the American Economic Association site. <https://doi.org/10.1257/aer.99.3.608>
