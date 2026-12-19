# An optimally fair coin toss

Moran, Naor and Segev constructed, assuming oblivious transfer, an $r$-round two-party coin-tossing protocol in which no efficient adversary biases the output by more than $O(1/r)$, matching Cleve's lower bound.

**Theorem (Moran–Naor–Segev, 2016).** Assume oblivious transfer protocols secure against malicious adversaries exist. For every polynomial $r = r(\lambda)$ there is an $r$-round two-party coin-tossing protocol in which honest parties output equal uniformly random bits, and for every probabilistic polynomial-time adversary corrupting one party (and possibly aborting at any point), the honest party's output bit is equal to $1$ with probability in $[1/2 - O(1/r), 1/2 + O(1/r)]$, up to an additive negligible term. This matches Cleve's $\Omega(1/r)$ lower bound up to constants.

## Expansion

A secure-with-abort dealer phase, implemented with oblivious transfer, prepares for each round a pair of authenticated, secret-shared backup values: before a secret, uniformly random special round $i^*$ the backup values are independent random bits, and from round $i^*$ on they equal the final output. Each round reveals one backup value to each party. An aborting adversary does not know $i^*$, so aborting gains bias only if it guesses $i^*$, which happens with probability $1/r$.

Key unstated prerequisites needed before this node is ready for formalization:

- Security with abort against malicious adversaries.
- Oblivious transfer and authenticated secret sharing.
- Cleve's bias lower bound for coin tossing.

## Depends on

- [Security with abort against malicious adversaries](../security-with-abort-against-malicious.md)

## Proof depends on

- [Security with abort against malicious adversaries](../security-with-abort-against-malicious.md)
- [Ideal 1-out-of-2, batched and 1-out-of-4 oblivious transfer](../oblivious-transfer-protocols/oblivious-transfer-functionalities.md)

## Sources

- T. Moran, M. Naor and G. Segev, "An Optimally Fair Coin Toss", J. Cryptology 29(3) (2016), 491–513, [https://doi.org/10.1007/s00145-015-9199-z](https://doi.org/10.1007/s00145-015-9199-z) (main theorem on optimally fair coin tossing).
