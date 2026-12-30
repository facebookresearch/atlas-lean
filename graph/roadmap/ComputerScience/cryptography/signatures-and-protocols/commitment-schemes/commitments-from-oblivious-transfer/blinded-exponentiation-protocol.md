# Blinded-exponentiation protocol

Let $\mathbb G$ be a group, $q \ne 0$ a natural number, and $H \colon X \to \mathbb G$ and $H' \colon X \times \mathbb G \to Y$ functions. The *blinded-exponentiation protocol* is played by a receiver with an input $x \in X$ and a sender with a key $k \in \mathbb Z/q\mathbb Z$. Each of them sends one message:

- the receiver draws its coins $\rho$ uniformly from the group $(\mathbb Z/q\mathbb Z)^*$ of units and sends $v = H(x)^\rho \in \mathbb G$;
- the sender answers with $w = v^k \in \mathbb G$, using no randomness;
- the receiver outputs $H'(x, w^{1/\rho}) \in Y$, where $1/\rho$ is the inverse of $\rho$ in $(\mathbb Z/q\mathbb Z)^*$.

Here $h^a$, for $h \in \mathbb G$ and $a \in \mathbb Z/q\mathbb Z$, is the [power of $h$ by the residue $a$](../../../public-key/diffie-hellman-key-exchange/gpow.md): it is $h^n$ for the representative $n \in \{0, \ldots, q - 1\}$ of $a$.

The definition describes the algebraic operations: it assumes nothing about $\mathbb G$, $H$ and $H'$, accepts every input and message, and makes no claim of correctness or security. For groups of prime order see [Correctness and blinding of the blinded-exponentiation Diffie–Hellman OPRF protocol](diffie-hellman-oprf-blinding.md).

## Sources

- S. Jarecki, A. Kiayias, H. Krawczyk and J. Xu, "Highly-Efficient and Composable Password-Protected Secret Sharing (Or: How to Protect Your Bitcoin Wallet Online)", IEEE European Symposium on Security and Privacy (EuroS&P), 2016, pp. 276-291 (the blinded evaluation protocol of the 2HashDH PRF).
- A. Davidson, A. Faz-Hernandez, N. Sullivan and C. A. Wood, "Oblivious Pseudorandom Functions (OPRFs) Using Prime-Order Groups", RFC 9497, December 2023, <https://doi.org/10.17487/RFC9497>, Section 3.3.1 (the blinded protocol).
