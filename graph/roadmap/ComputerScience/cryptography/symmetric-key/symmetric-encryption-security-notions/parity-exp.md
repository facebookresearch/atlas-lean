# Parity Exp

For a symmetric cipher on the message space $\{0,1\}^L$, a distribution of random coins and an adversary $A$ that maps a ciphertext $c$ and coins $r$ to a bit $A(c, r)$, the parity experiment samples a uniform message $m \in \{0,1\}^L$, a key $k$ from the key distribution, a ciphertext $c$ of $m$ under $\mathrm{Enc}_k$ and coins $r$, and outputs $1$ exactly when $A(c, r) = \bigoplus_i m_i$.
