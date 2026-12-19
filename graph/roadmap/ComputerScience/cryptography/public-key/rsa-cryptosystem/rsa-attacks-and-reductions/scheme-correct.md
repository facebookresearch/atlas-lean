# Correctness of Paillier encryption

For a positive integer $N$ with
$\gcd(N, \varphi(N)) = 1$, where $\varphi$ is Euler's totient function, Paillier encryption with
public key $N$ and secret key $\varphi(N)$ is perfectly correct: for the generated key pair, every
message $m \in \mathbb{Z}_N$ and every ciphertext $c$ that encryption of $m$ outputs with positive
probability, decryption of $c$ returns $m$.

## Sources

- derived here, for [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (Exercise 11.13(a), p. 462)](<https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_6.pdf>). Correctness for $N = pq$ is also credited to [P. Paillier, *Public-Key Cryptosystems Based on Composite Degree Residuosity Classes*, EUROCRYPT 1999, LNCS 1592, pp. 223–238](<https://doi.org/10.1007/3-540-48910-X_16>) (not read; unverified) and to [J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, 3rd edition, CRC Press, 2020](<https://doi.org/10.1201/9781351133036>) (not read; unverified).
