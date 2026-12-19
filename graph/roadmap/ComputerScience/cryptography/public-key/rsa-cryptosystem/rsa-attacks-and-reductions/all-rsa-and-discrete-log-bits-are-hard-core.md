# All RSA and discrete-logarithm bits are hard-core

Håstad and Näslund proved that predicting any single bit of an RSA-encrypted message better than the trivial guess is as hard as inverting RSA, with analogous results for Rabin and for discrete exponentiation.

**Theorem (Håstad–Näslund, 2004).** Let $N$ be an RSA modulus of bit length $n$, $e$ a public exponent coprime to $\varphi(N)$, and for $x \in \mathbb{Z}_N = \{0, 1, \dots, N-1\}$ let $b_i(x)$ be the $i$-th bit of the binary representation of $x$, with $i = 0$ the least significant bit. For a bit position $i \in \{0, \dots, n-1\}$ say that an oracle $\mathcal{O}$ predicts $b_i$ with advantage $\varepsilon$ if, for $x$ uniform in $\mathbb{Z}_N$, $\Pr[\mathcal{O}(x^e \bmod N) = b_i(x)] \ge \max_{\beta \in \{0,1\}} \Pr[b_i(x) = \beta] + \varepsilon$, that is, better than the best constant guess for that bit. Then there is a probabilistic algorithm that, given $N$, $e$, $i$ and oracle access to any $\mathcal{O}$ predicting $b_i$ with advantage $\varepsilon$, inverts $x \mapsto x^e \bmod N$ on every input with probability at least $1/2$, in time polynomial in $n$ and $1/\varepsilon$. The same holds for the Rabin function $x \mapsto x^2 \bmod N$ on its natural domain. For discrete exponentiation $x \mapsto g^x \bmod p$, the analogous statement for the bits of $x \in \mathbb{Z}_{p-1}$ holds for all but an $o(1)$ fraction of primes $p$ of a given length, with respect to a generator $g$ of $\mathbb{Z}_p^*$.

## Expansion

The reduction first converts the predictor into one for a related, nearly unbiased predicate by randomizing the input multiplicatively, $x \mapsto a x$, which RSA allows since $(a x)^e = a^e x^e$. Bits in the middle of the representation are handled by the Alexi–Chor–Goldreich–Schnorr technique: pairwise-independent samples of multiples of $x$ whose relevant bits are known up to small uncertainty allow majority decoding of the bits of a related value, recovering $x$ by a binary-search style procedure. Bits near the top or bottom require separate arguments that account for their bias, which is why the advantage is measured against the best constant guess rather than against $1/2$. The discrete-logarithm case replaces multiplication by addition in the exponent and needs the order $p - 1$ to avoid certain arithmetic degeneracies, which holds for almost all primes.

Key unstated prerequisites needed before this node is ready for formalization:

- Predictors with advantage measured against the bias of the predicted bit, and their amplification.
- Pairwise-independent sampling and majority decoding in the Alexi–Chor–Goldreich–Schnorr framework.
- Random self-reducibility of RSA, Rabin and discrete exponentiation.

## Depends on

- [Trapdoor permutations](../../hardness-assumptions/trapdoor-permutations.md)

## Proof depends on

- [An oracle for the RSA half predicate inverts RSA](rsa-half-predicate-inversion.md)

## Sources

- J. Håstad and M. Näslund, "The security of all RSA and discrete log bits", J. ACM 51(2) (2004), 187–230, [https://doi.org/10.1145/972639.972642](https://doi.org/10.1145/972639.972642) (the main theorems on individual RSA bits, the Rabin extension, and the discrete-logarithm theorem for almost all primes).
