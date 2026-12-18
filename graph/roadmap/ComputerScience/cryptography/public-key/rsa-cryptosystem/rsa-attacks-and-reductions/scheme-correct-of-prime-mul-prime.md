# Correctness for the moduli of the DCR assumption

If $N = pq$ for distinct odd primes $p$
and $q$ of the same bit length, then Paillier encryption with public key $N$ and secret key
$\varphi(N)$, Euler's totient of $N$, is perfectly correct: decryption returns every message from
every ciphertext that its encryption outputs with positive probability.

## Sources

- derived here, for [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (Exercise 11.13(a), p. 462)](<https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_6.pdf>). Correctness for these moduli is also credited to [P. Paillier, *Public-Key Cryptosystems Based on Composite Degree Residuosity Classes*, EUROCRYPT 1999, LNCS 1592, pp. 223–238](<https://doi.org/10.1007/3-540-48910-X_16>) (not read; unverified) and to [J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, 3rd edition, CRC Press, 2020](<https://doi.org/10.1201/9781351133036>) (not read; unverified).
