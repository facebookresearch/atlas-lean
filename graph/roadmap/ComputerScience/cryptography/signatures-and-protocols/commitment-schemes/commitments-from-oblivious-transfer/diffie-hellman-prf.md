# Diffie–Hellman PRF

Let $\mathbb G$ be a group, $q$ a natural number, and $H \colon X \to \mathbb G$ and $H' \colon X \times \mathbb G \to Y$ functions. The *Diffie–Hellman PRF* with key $k \in \mathbb Z/q\mathbb Z$ maps $x \in X$ to

$$
F'(k, x) = H'(x, H(x)^k).
$$

Here $h^a$, for $h \in \mathbb G$ and $a \in \mathbb Z/q\mathbb Z$, is the [power of $h$ by the residue $a$](../../../public-key/diffie-hellman-key-exchange/gpow.md): it is $h^n$ for the representative $n \in \{0, \ldots, q - 1\}$ of $a$ when $q > 0$, and $h^{|a|}$ when $q = 0$, in which case $\mathbb Z/q\mathbb Z = \mathbb Z$.

In the intended use $\mathbb G$ is cyclic of prime order $q$ and $H$ and $H'$ are hash functions. None of this is assumed, the key may be $0$, and inputs $x$ with $H(x) = 1$ are accepted. The name does not assert that the function is pseudorandom.

## Sources

- S. Jarecki, A. Kiayias, H. Krawczyk and J. Xu, "Highly-Efficient and Composable Password-Protected Secret Sharing (Or: How to Protect Your Bitcoin Wallet Online)", IEEE European Symposium on Security and Privacy (EuroS&P), 2016, pp. 276-291 (the 2HashDH PRF $f_k(x) = H_2(x, H_1(x)^k)$).
- A. Davidson, A. Faz-Hernandez, N. Sullivan and C. A. Wood, "Oblivious Pseudorandom Functions (OPRFs) Using Prime-Order Groups", RFC 9497, December 2023, <https://doi.org/10.17487/RFC9497>, Section 3.3.1.
