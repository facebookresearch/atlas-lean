# Cayley-graph cryptographic hash function

Given a finite group $G$ with generating subset $S = \{g_0, \dots, g_{k-1}\}$, a Cayley-graph hash function maps a message $m = m_1 m_2 \cdots m_\ell \in \{0, \dots, k-1\}^\ell$ to the group product $H(m) = g_{m_1} g_{m_2} \cdots g_{m_\ell} \in G$, reducing collision resistance to finding short relations in $G$.

Let $G$ be a finite group and let $S = \{g_0, g_1, \dots, g_{k-1}\} \subseteq G$ be a generating set (typically of small size $k \ge 2$). The **Cayley-graph hash function** associated with $(G, S)$ maps any finite message $m = (m_1, \dots, m_\ell) \in \{0, \dots, k-1\}^\ell$ (with $\ell \ge 0$) to the vertex of the Cayley graph $\operatorname{Cay}(G, S)$ reached by the walk starting at the identity $1_G$ and stepping by $g_{m_1}, \dots, g_{m_\ell}$:

$$
H_{G, S}(m_1, \dots, m_\ell) = g_{m_1} g_{m_2} \cdots g_{m_\ell} \in G.
$$

Two key structural properties hold automatically:

1. **Concatenation homomorphism:** $H_{G,S}(m \parallel m') = H_{G,S}(m) \cdot H_{G,S}(m')$, enabling parallel evaluation.
2. **Graph-theoretic security correspondence:** A collision $H_{G,S}(m) = H_{G,S}(m')$ ($m \neq m'$) is equivalent to a nontrivial relation $g_{m_1} \cdots g_{m_\ell} = g_{m'_1} \cdots g_{m'_{\ell'}}$ (a closed walk in $\operatorname{Cay}(G, S)$), while preimage resistance is equivalent to the **representation problem** of expressing a target element $h \in G$ as a short word in $S$. In the Tillich–Zémor construction, $G = \mathrm{SL}_2(\mathbb{F}_{2^n})$ with two explicit matrices $A, B$.

## Depends on

- [Bounded universal hash functions](../bounded-universal-hash-functions.md)

## Proof depends on

None.

## Sources

- J.-P. Tillich and G. Zémor, "Hashing with $\mathrm{SL}_2$", in *CRYPTO '94*, Lecture Notes in Computer Science 839, Springer, 1994, pp. 40–49, [doi:10.1007/3-540-48658-5_5](https://doi.org/10.1007/3-540-48658-5_5).
- G. Zémor, "Hash functions and Cayley graphs", *Designs, Codes and Cryptography* **4** (1994), 381–394, [doi:10.1007/BF01388652](https://doi.org/10.1007/BF01388652).
