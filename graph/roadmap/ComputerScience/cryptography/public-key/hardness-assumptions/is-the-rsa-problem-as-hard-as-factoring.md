# Is the RSA problem as hard as factoring?

Factoring the modulus inverts RSA; the open question is whether, conversely, inverting RSA is as hard as factoring.

Let $\ell = \ell(\lambda) > 2$ and an odd $e = e(\lambda) > 2$ be polynomially bounded, efficiently computable functions of a security parameter $\lambda$. Key generation $\mathrm{RSAGen}(\ell, e)$ draws a random $\ell$-bit prime $p$ with $\gcd(e, p - 1) = 1$ and a random $\ell$-bit prime $q \ne p$ with $\gcd(e, q - 1) = 1$, and outputs the modulus $n = pq$ with the exponents $e$ and $d = e^{-1} \bmod (p-1)(q-1)$. For this key generation, consider the [RSA-inversion advantage](rsa-advantage.md) of an inverter, its probability of winning the [RSA-inversion experiment](rsa-game.md), which gives it $(n, e, y)$ for a uniform unit $y \in (\mathbb{Z}/n)^\times$ and asks for $x$ with $x^e = y$, and the [factoring advantage](factor-advantage.md) of an algorithm, its probability of winning the [factoring experiment](factor-game.md), which gives it $n$ and asks for a nontrivial factorization.

**Question.** Suppose every [efficient](../../security-games/asymptotic-security/efficient-adversaries.md) algorithm has [negligible](../../security-games/asymptotic-security/negligible-adv.md) factoring advantage. Does every efficient inverter then have negligible RSA-inversion advantage? That is, is the RSA problem as hard as factoring? A classical probabilistic polynomial-time reduction that turns any inverter with non-negligible advantage into a factoring algorithm with non-negligible advantage would answer it.

## Depends on

- [RSA-inversion experiment](rsa-game.md)
- [RSA-inversion advantage](rsa-advantage.md)
- [Factoring experiment](factor-game.md)
- [Factoring advantage](factor-advantage.md)
- [Efficient adversaries](../../security-games/asymptotic-security/efficient-adversaries.md)
- [Negligible advantage](../../security-games/asymptotic-security/negligible-adv.md)

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above.

- Of the question: "A natural question is whether there is a shortcut that lets us solve the RSA problem without factoring $n$. While there is likely no shortcut, and the three step algorithm above is the best possible, proving that the RSA problem is as hard as factoring remains an open problem" (Boneh and Shoup, §16.4). The other direction holds: [an RSA inverter built from a factoring algorithm succeeds whenever the factoring algorithm does](factor-advantage-le-rsa-advantage.md).
- Of restricted reductions: "We show that an algebraic reduction from factoring to breaking low-exponent RSA can be converted into an efficient factoring algorithm. Thus, in effect an oracle for breaking RSA does not help in factoring integers" (Boneh and Venkatesan, abstract).
- Of generic algorithms: "We show that a generic ring algorithm for breaking RSA in $\mathbb{Z}_N$ can be converted into an algorithm for factoring the corresponding RSA-modulus $N$. Our results imply that any attempt at breaking RSA without factoring $N$ will be non-generic and hence will have to manipulate the particular bit-representation of the input in $\mathbb{Z}_N$" (Aggarwal and Maurer, abstract).

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, January 2023, <https://toc.cryptobook.us/>, Section 10.3 (RSAGen, Attack Game 10.3 and Definition 10.5) and Section 16.4 (the open problem).
- D. Boneh and R. Venkatesan, *Breaking RSA may not be equivalent to factoring*, EUROCRYPT 1998, abstract. <http://crypto.stanford.edu/~dabo/abstracts/no_rsa_red.html>
- D. Aggarwal and U. Maurer, *Breaking RSA generically is equivalent to factoring*, IACR ePrint 2008/260 (EUROCRYPT 2009), abstract. <https://eprint.iacr.org/2008/260>
