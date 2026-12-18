# Diffie–Hellman oblivious pseudorandom functions

Let $n\in\mathbb N$ be a security parameter. For each $n$, let $\mathbb G_n$ be a cyclic group of prime order $q_n$, let $X_n$ and $Y_n$ be finite nonempty sets, and let $H_n:X_n\to\mathbb G_n\setminus\{1\}$ and $H'_n:X_n\times\mathbb G_n\to Y_n$ be hash functions, so that $H_n(x)\ne 1$ for every $x\in X_n$. Inputs that hash to the identity, which RFC 9497 rejects, are thus left out of $X_n$. Let $k\in\mathbb Z_{q_n}$ be the secret key. The Diffie–Hellman keyed map is $F'_n(k,x)=H'_n(x,H_n(x)^k)$. When $n$ is fixed, the index is dropped: $\mathbb G$, $q$, $X$, $Y$, $H$, $H'$ and $F'$.

An *oblivious PRF protocol* lets a receiver with input $x\in X_n$ obtain $F'_n(k,x)$ from a sender holding $k$, with three requirements:

- *Input and output privacy.* The sender's view reveals neither the receiver's input nor the output. For the input this holds against a sender with unbounded computation: the distribution of the sender's view does not depend on $x$.
- *Key privacy.* A receiver running in time polynomial in $n$ learns nothing about $k$ beyond one evaluation of $F'_n(k,\cdot)$ per run of the protocol.
- *Pseudorandomness.* The family of keyed functions $F'_n:\mathbb Z_{q_n}\times X_n\to Y_n$ is PRF-secure relative to probabilistic polynomial-time distinguishers: for a uniform key $k\in\mathbb Z_{q_n}$, every such distinguisher has PRF advantage negligible in $n$ against $F'_n$.

In the abstract blinded-exponentiation protocol, the receiver samples $\rho$ uniformly in $\mathbb Z_q^*$ and sends $v=H(x)^\rho$. The sender returns $w=v^k$, and the receiver outputs $H'(x,w^{1/\rho})$, with $1/\rho$ taken modulo $q$. This describes the algebraic operations, not a security claim for arbitrary hash functions.

## Depends on

- [PRF advantage](../../../symmetric-key/pseudorandom-functions/prf-advantage.md)
- [Asymptotic PRF security relative to a class of distinguishers](../../../symmetric-key/pseudorandom-functions/prfsecure.md)

## Sources

- S. Jarecki, A. Kiayias, H. Krawczyk and J. Xu, "Highly-Efficient and Composable Password-Protected Secret Sharing (Or: How to Protect Your Bitcoin Wallet Online)", IEEE European Symposium on Security and Privacy (EuroS&P), 2016, pp. 276-291 (the 2HashDH PRF $f_k(x) = H_2(x, H_1(x)^k)$ and its blinded evaluation protocol).
- A. Davidson, A. Faz-Hernandez, N. Sullivan and C. A. Wood, "Oblivious Pseudorandom Functions (OPRFs) Using Prime-Order Groups", RFC 9497, December 2023, <https://doi.org/10.17487/RFC9497>, Sections 1 and 7.1 (the requirements of an OPRF protocol, with unconditional input secrecy), Section 3.3.1 (the blinded protocol and the rejection of inputs hashed to the identity) and Section 7.2.1 (the assumptions behind its security).
