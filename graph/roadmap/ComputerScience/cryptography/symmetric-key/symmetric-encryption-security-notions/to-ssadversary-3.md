# To SSAdversary

For $L \ge 1$, a distribution of random coins and an adversary $A$ that maps a ciphertext $c$ and coins $r$ to a bit $A(c, r)$, this is the adversary for the one-time semantic-security game that samples a uniform message $m_0 \in \{0,1\}^L$ of parity $0$, an independent uniform message $m_1 \in \{0,1\}^L$ of parity $1$ and coins $r$, submits $(m_0, m_1)$ as its challenge pair without any encryption query, and outputs $A(c, r)$ on the challenge ciphertext $c$.
