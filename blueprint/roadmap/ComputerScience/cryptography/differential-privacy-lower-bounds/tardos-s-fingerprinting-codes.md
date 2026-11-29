# Tardos's fingerprinting codes

There is an absolute constant $K$ such that, for every integer $n \ge 1$ and every $\xi \in (0, 1]$, there is an $(n, d)$-fingerprinting code with security $\xi$, as [Fingerprinting codes](../differential-privacy/fingerprinting-codes.md) defines it, of some length $d \le K n^2 \log(n/\xi)$, where $\log$ is the natural logarithm.

## Proof sketch

Take Tardos's code as Bun, Ullman and Vadhan restate it (their Figure 8), with Tardos's bounds on accusing an innocent user and on accusing no one on a feasible word (their Lemma 6.7 and Claim 6.9). Tardos's generator draws its biases from a continuous distribution, while the generator of [Fingerprinting codes](../differential-privacy/fingerprinting-codes.md) draws the codebook and the key from a probability mass function. Taking the codebook itself as the key, and letting tracing average its output over the biases given the codebook, gives a code of that kind with the same probabilities in the tracing game, as the adversary sees only codewords.

## Remarks

- Tardos's code, as Bun, Ullman and Vadhan restate it (their Figure 8), has length $d = 100 n^2 \log(n/\xi)$. Its generator draws, for each column $j$, a bias $p_j = \sin^2 r_j$ with $r_j$ uniform on $[t', \pi/2 - t']$, where $\sin^2 t' = 1/(300 n)$, and then each entry $c_{ij}$ independently, equal to $1$ with probability $p_j$; the key holds the codebook and the biases. Tracing computes for each user the score of [Tardos score](../differential-privacy/tardos-score.md), with the weights of [Tardos weight](../differential-privacy/tardos-weight.md), and accuses a user whose score reaches a threshold of order $n \log(n/\xi)$, or no one if there is none.
- Bun, Ullman and Vadhan state an asymptotic form for a given length (their Theorem 3.2, printed for $\xi \in [0, 1]$): for every $d$ there is an $(n, d)$-fingerprinting code with security $\xi$ for $n = \tilde\Omega(\sqrt{d / \log(1/\xi)})$ users, where $\tilde\Omega$ hides polylogarithmic factors, a nearly optimal number of users for that length.

## Depends on

- [Fingerprinting codes](../differential-privacy/fingerprinting-codes.md)

## Proof depends on

- [Tardos soundness fixed bias](../differential-privacy/tardos-soundness-fixed-bias.md)

## Sources

- M. Bun, J. Ullman and S. Vadhan, "Fingerprinting codes and the price of approximate differential privacy", *SIAM Journal on Computing* 47(5):1888–1938, 2018, <https://arxiv.org/abs/1311.3158> (version 3): Section 3.1, Theorem 3.2 (an asymptotic form of the result, credited to Tardos, for codes of a given length); Section 6.2, Figure 8 (Tardos's code, of length $100 n^2 \log(n/\xi)$), with Lemma 6.7 and Claim 6.9, Tardos's bounds on accusing an innocent user and on accusing no one, restated without proof. Claim 6.9 bounds the probability of accusing no one on a feasible word by $\xi^{\sqrt n / 4}$, which for $\xi < 1$ is at most $\xi$ only for $n \ge 16$, so the statement keeps an absolute constant in place of $100$.
- G. Tardos, "Optimal probabilistic fingerprint codes", *Journal of the ACM* 55(2), Article 10, 2008, DOI [10.1145/1346330.1346335](https://doi.org/10.1145/1346330.1346335), the construction and its analysis.
