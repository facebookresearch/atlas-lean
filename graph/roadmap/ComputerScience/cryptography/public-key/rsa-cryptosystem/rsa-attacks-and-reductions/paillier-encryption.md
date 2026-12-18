# Paillier encryption

Fix a positive integer $N$, the public key; $N$ need not be a product of two primes, and $N = 1$ is
allowed. The secret key is $\varphi(N)$, Euler's totient of $N$. Paillier encryption for $N$ is the
public-key encryption scheme with message space $\mathbb{Z}_N$ and ciphertext space
$\mathbb{Z}_{N^2}^*$, the group of units modulo $N^2$, given as follows.

- Key generation returns the pair $(N, \varphi(N))$.
- Encryption of $m \in \mathbb{Z}_N$ draws a uniform unit $r \in \mathbb{Z}_{N^2}^*$ and returns
  $c = (1 + N)^m r^N \bmod N^2$, with the exponent $m$ read as its representative in
  $\{0, \dots, N - 1\}$. It ignores its public-key argument and always uses $N$.
- Decryption of a ciphertext $c$ with a secret key $\varphi \in \mathbb{N}$ never fails and returns

    $$\frac{(c^{\varphi} \bmod N^2) - 1}{N} \cdot \varphi^{-1} \bmod N,$$

  where $c^{\varphi} \bmod N^2$ is the representative in $\{0, \dots, N^2 - 1\}$, the subtraction
  is truncated at zero and the division by $N$ rounds down. Here $\varphi^{-1}$ is the inverse of
  $\varphi$ modulo $N$ when $\gcd(N, \varphi) = 1$. In general it is the coefficient $s$ of
  $\varphi \bmod N$ in the Bézout identity $s\,(\varphi \bmod N) + tN = \gcd(\varphi, N)$ computed
  by the extended Euclidean algorithm, read modulo $N$; it satisfies
  $\varphi s \equiv \gcd(\varphi, N) \pmod N$.

## Remarks

Other pages state these related results.

- [Powers of $1 + N$ modulo $N^2$](val-one-plus-n-pow.md): $(1 + N)^a = 1 + aN$ modulo $N^2$.
- [The Paillier isomorphism](units-equiv.md): when $\gcd(N, \varphi(N)) = 1$, the map
  $(a, b) \mapsto (1 + N)^a b^N$ is an isomorphism
  $\mathbb{Z}_N \times \mathbb{Z}_N^* \cong \mathbb{Z}_{N^2}^*$.
- [Correctness of Paillier encryption](scheme-correct.md): when $\gcd(N, \varphi(N)) = 1$,
  decryption with the secret key $\varphi(N)$ returns $m$ from every encryption of $m$.
- [Products of two distinct odd primes of the same bit length are coprime to their totient](coprime-totient-of-prime-mul-prime.md):
  $N = pq$ for distinct odd primes $p, q$ of the same bit length satisfies
  $\gcd(N, \varphi(N)) = 1$.
- [Correctness for the moduli of the DCR assumption](scheme-correct-of-prime-mul-prime.md): the scheme is correct for
  such $N = pq$.

## Sources

- D. Boneh and V. Shoup, [*A Graduate Course in Applied Cryptography*](https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_6.pdf), version 0.6, January 2023, Exercise 11.13, p. 462: the scheme for $N = pq$ with $p, q$ distinct random primes of the same bit length, with secret key $(p - 1)(q - 1)/2$ and decryption left as Exercise 11.13(a). The decryption above, with secret key $\varphi(N)$, is this definition's choice.
- P. Paillier, "Public-Key Cryptosystems Based on Composite Degree Residuosity Classes", Advances in Cryptology (EUROCRYPT 1999), LNCS 1592, 1999, pp. 223–238 (not read; unverified).
- J. Katz and Y. Lindell, "Introduction to Modern Cryptography", 3rd edition, CRC Press, 2020 (not read; unverified).
