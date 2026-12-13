# Semantic security implies security against parity prediction

Let $L \ge 1$, and let a symmetric cipher on the message space $\{0,1\}^{L}$ consist of a key distribution, a probabilistic encryption $\mathrm{Enc}_k$ and a decryption. Let $A$ be an adversary that, given a ciphertext $c$ and random coins $r$ drawn from a fixed distribution, outputs a bit $A(c, r)$. In the *parity experiment*, a uniform message $m \in \{0,1\}^{L}$, a key $k$, a ciphertext $c$ of $m$ under $\mathrm{Enc}_k$ and the coins $r$ are sampled, and $A$ wins when $A(c, r) = \bigoplus_i m_i$.

Let $B$ be the adversary built from $A$ for the one-time semantic-security game: it samples a uniform message $m_0$ of parity $0$, an independent uniform message $m_1$ of parity $1$ and coins $r$ for $A$, submits $(m_0, m_1)$ as its challenge pair, and outputs $A(c, r)$ on the challenge ciphertext $c$. In experiment $b \in \{0, 1\}$ the challenge is an encryption of $m_b$ under a fresh key, and the experiment outputs $B$'s bit. Then $B$ makes no encryption queries, and

$$\Pr[A \text{ wins the parity experiment}] \le \tfrac12 + \bigl|\Pr[\text{experiment } 0 \text{ outputs } 1] - \Pr[\text{experiment } 1 \text{ outputs } 1]\bigr|.$$

## Expansion

Statement prerequisites:

- [Semantic security with error $\varepsilon$](../../security-games/semantic-security-and-indistinguishability/semantically-secure.md)

## Sources

- D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", draft textbook, version 0.6, 2023.
