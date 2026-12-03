# Pseudorandom coins derived from a pseudorandom function

For each security parameter $n$, let $F_n$ be a function family with $N(n)$-bit keys, inputs and outputs, let $\ell(n) \le N(n)$, and let $\mathrm{pad}_n$ be an injection of the request words of length less than $N(n)$ into $\{0,1\}^{N(n)}$. Consider an adaptive experiment $D$ with uniform coins $s$ from a finite nonempty set $S_n$ that makes requests $w$, receives $\ell(n)$-bit answers and outputs a bit, in two games:
- in the *real* game, a uniform key $k$ and the coins $s$ are drawn independently, and each request $w$ is answered by the first $\ell(n)$ bits of $F_n(k, \mathrm{pad}_n(w))$;
- in the *ideal* game, with the same coins, a lazily sampled random function, from the empty table, answers each fresh request by an independent uniform $\ell(n)$-bit string and each repeated request by its recorded answer.

Then for every $n$ and every experiment $D$, the absolute difference of the acceptance probabilities of $D$ in the two games equals the PRF advantage against $F_n$ of the simulation of $D$ that keeps its coins, sends one padded query per request and truncates each answer to $\ell(n)$ bits. Consequently, if $F$ is PRF-secure against a class of distinguisher families, then every family of experiments whose simulations lie in that class has negligible advantage.

## Remarks

The source's setting is a PRF with $N$-bit keys, inputs and outputs, request words $w$ of length less than $N$ padded prefix-freely to $N$ bits, and the first $\ell \le N$ bits of $F(k, \mathrm{pad}(w))$ as the coins for $w$: any efficient experiment in which a stateless algorithm derives its coins for request $w$ in this way is indistinguishable from the same experiment where each distinct request receives independent uniform coins and repeated requests receive the same coins (the PRF replacement argument of Boneh and Shoup, with Goldreich's stateless application). Here no running-time model is imposed: efficiency is the class of distinguisher families, which must contain the padded simulations. Different padded words are never proper prefixes of one another, since they all have the same length; the statement includes $\ell(n) = 0$, one empty answer, and $N(n) = 0$, no requests.

## Proof sketch

Distinct requests pad to distinct PRF inputs; replace $F(k, \cdot)$ by a lazily sampled random function, whose answers on distinct inputs are independent and uniform.

## Sources

- D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", draft textbook, version 0.6, 2023.
- O. Goldreich, "Two Remarks Concerning the Goldwasser-Micali-Rivest Signature Scheme", Advances in Cryptology (CRYPTO 1986), LNCS 263, 1987.
