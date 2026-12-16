# Diffie–Hellman oblivious pseudorandom functions

Let $\mathbb G$ be a cyclic group of prime order $q$. Let $H:X\to\mathbb G$ and $H':X\times\mathbb G\to Y$ be hash functions, with $H(x)\ne 1$ for every valid input $x$. Let $k\in\mathbb Z_q$ be the secret key. The Diffie–Hellman keyed map is $F'(k,x)=H'(x,H(x)^k)$.

An *oblivious PRF protocol* lets a receiver with input $x$ obtain $F'(k,x)$ from a sender holding $k$. The sender's view reveals neither the receiver's input nor the output. The receiver learns no efficiently obtainable information about the key beyond the evaluations it obtains. The underlying function must be pseudorandom: for a uniformly sampled secret key, an efficient algorithm with oracle access cannot distinguish $F'(k,\cdot)$ from a uniformly chosen function $X\to Y$ with more than negligible advantage.

In the abstract blinded-exponentiation protocol, the receiver samples $\rho$ uniformly in $\mathbb Z_q^*$ and sends $v=H(x)^\rho$. The sender returns $w=v^k$, and the receiver outputs $H'(x,w^{1/\rho})$, with $1/\rho$ taken modulo $q$. This describes the algebraic operations, not a security claim for arbitrary hash functions.

## Sources

- S. Jarecki, A. Kiayias, H. Krawczyk and J. Xu, "Highly-Efficient and Composable Password-Protected Secret Sharing (Or: How to Protect Your Bitcoin Wallet Online)", IEEE European Symposium on Security and Privacy (EuroS&P), 2016, pp. 276-291 (the 2HashDH PRF $f_k(x) = H_2(x, H_1(x)^k)$ and its blinded evaluation protocol).
- A. Davidson, A. Faz-Hernandez, N. Sullivan and C. A. Wood, "Oblivious Pseudorandom Functions (OPRFs) Using Prime-Order Groups", RFC 9497, December 2023, <https://doi.org/10.17487/RFC9497>, Sections 1 and 7.1 (the requirements of an OPRF protocol), Section 3.3.1 (the blinded protocol and the rejection of inputs hashed to the identity) and Section 7.2.1 (the assumptions behind its security).
