# Is the RSA problem as hard as factoring?

Factoring the modulus inverts RSA; the open question is whether, conversely, inverting RSA is as hard as factoring.

Let $\ell = \ell(\lambda) > 2$ and an odd $e = e(\lambda) > 2$ be polynomially bounded, efficiently computable functions of a security parameter $\lambda$ such that, for every $\lambda$, at least two $\ell$-bit primes $p$ have $\gcd(e, p - 1) = 1$, so that the following key generation has an output. Key generation $\mathrm{RSAGen}(\ell, e)$ draws a random $\ell$-bit prime $p$ with $\gcd(e, p - 1) = 1$ and a random $\ell$-bit prime $q \ne p$ with $\gcd(e, q - 1) = 1$, and outputs the modulus $n = pq$ with the exponents $e$ and $d = e^{-1} \bmod (p-1)(q-1)$.

For this key generation, the [RSA-inversion experiment](rsa-game.md) gives an inverter $(n, e, y)$ for a uniform unit $y \in (\mathbb{Z}/n)^\times$, rather than the $y = x^e$ for a uniform $x \in \mathbb{Z}_n$ of Boneh and Shoup's Attack Game 10.3, and asks for $x$ with $x^e = y$; the [RSA-inversion advantage](rsa-advantage.md) of the inverter is its probability of winning. The [factoring experiment](factor-game.md) gives an algorithm $n$ and asks for a nontrivial factorization; the [factoring advantage](factor-advantage.md) of the algorithm is its probability of winning.

**Question.** Suppose every [efficient](../../security-games/asymptotic-security/efficient-adversaries.md) algorithm has [negligible](../../security-games/asymptotic-security/negligible-adv.md) factoring advantage. Does every efficient inverter then have negligible RSA-inversion advantage? That is, is the RSA problem as hard as factoring? A classical probabilistic polynomial-time reduction that turns any inverter with non-negligible advantage into a factoring algorithm with non-negligible advantage would answer it affirmatively. Efficient means classical probabilistic polynomial time here, since a randomized polynomial-time quantum algorithm factors integers (Shor).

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

- Boneh and Shoup, Section 16.4: "A natural question is whether there is a shortcut that lets us solve the RSA problem without factoring $n$. While there is likely no shortcut, […] proving that the RSA problem is as hard as factoring remains an open problem."
- Boneh and Shoup, Section 10.3, on the other direction: "It is clear that if $\mathcal{T}_{\mathrm{RSA}}$ is one-way, then it must be hard to factor $n$; indeed, if it were easy to factor $n$, then one could compute $d$ in exactly the same way as is done in algorithm RSAGen, and then use $d$ to compute $x = y^d$." Its concrete form: [an RSA inverter built from a factoring algorithm succeeds whenever the factoring algorithm does](factor-advantage-le-rsa-advantage.md).
- Boneh and Venkatesan, abstract: "We show that an algebraic reduction from factoring to breaking low-exponent RSA can be converted into an efficient factoring algorithm. Thus, in effect an oracle for breaking RSA does not help in factoring integers."
- Aggarwal and Maurer, abstract: "We show that a generic ring algorithm for breaking RSA in $\mathbb{Z}_N$ can be converted into an algorithm for factoring the corresponding RSA-modulus $N$. Our results imply that any attempt at breaking RSA without factoring $N$ will be non-generic and hence will have to manipulate the particular bit-representation of the input in $\mathbb{Z}_N$."
- [The RSA assumption with a uniform unit preimage](../rsa-cryptosystem/rsa-attacks-and-reductions/rsa-unit-preimage-variant.md) relates the uniform-unit challenge to the challenge of Attack Game 10.3.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, January 2023, <https://toc.cryptobook.us/>, Section 10.3 (RSAGen, Attack Game 10.3 and Definition 10.5) and Section 16.4 (the open problem).
- D. Boneh and R. Venkatesan, "Breaking RSA may not be equivalent to factoring", *Advances in Cryptology – EUROCRYPT '98*, Lecture Notes in Computer Science 1403, Springer, 1998, pp. 59–71, doi:10.1007/BFb0054117; abstract, <http://crypto.stanford.edu/~dabo/abstracts/no_rsa_red.html>.
- D. Aggarwal and U. Maurer, "Breaking RSA generically is equivalent to factoring", *Advances in Cryptology – EUROCRYPT 2009*, Lecture Notes in Computer Science 5479, Springer, 2009, pp. 36–53, doi:10.1007/978-3-642-01001-9_2; abstract of IACR ePrint 2008/260 as of its last revision, 2014-10-17, <https://eprint.iacr.org/2008/260>.
- P. W. Shor, "Polynomial-time algorithms for prime factorization and discrete logarithms on a quantum computer", *SIAM Journal on Computing* 26(5):1484–1509, 1997, doi:10.1137/S0097539795293172; abstract, arXiv:quant-ph/9508027v2.
