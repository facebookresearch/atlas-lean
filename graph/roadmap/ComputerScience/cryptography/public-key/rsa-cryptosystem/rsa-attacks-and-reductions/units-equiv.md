# The Paillier isomorphism

For a positive integer $N$ with $\gcd(N, \varphi(N)) = 1$, where
$\varphi$ is Euler's totient function, the map $(a, b) \mapsto (1 + N)^a b^N$, from the product of
the additive group $\mathbb{Z}_N$ and the group of units modulo $N$ to the group of units modulo
$N^2$, is a group isomorphism $\mathbb{Z}_N \times \mathbb{Z}_N^* \cong \mathbb{Z}_{N^2}^*$. Here
the exponent $a$ is read in $\{0, \dots, N - 1\}$ and $b^N$ is the $N$th power modulo $N^2$ of a
unit modulo $N^2$ that reduces to $b$ modulo $N$, chosen among all such units.

## Sources

- derived here, for the isomorphism that Paillier encryption uses; the map comes from the ciphertexts $g^m h^n$ of [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (Exercise 11.13, p. 462)](<https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_6.pdf>). The isomorphism for $N = pq$ is also credited to [P. Paillier, *Public-Key Cryptosystems Based on Composite Degree Residuosity Classes*, EUROCRYPT 1999, LNCS 1592, pp. 223–238](<https://doi.org/10.1007/3-540-48910-X_16>) (not read; unverified) and to [J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, 3rd edition, CRC Press, 2020](<https://doi.org/10.1201/9781351133036>) (not read; unverified).
