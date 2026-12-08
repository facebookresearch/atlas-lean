# Pedersen's information-theoretically hiding verifiable secret sharing

Replacing Feldman's group commitments with Pedersen commitments $C_j = g^{a_j} h^{b_j}$ eliminates the leakage of $g^s$, yielding perfect hiding against $t$ corrupted parties and computational binding under discrete logarithm.

Let $\mathbb{G}$ be a cyclic group of prime order $q$ with two independent generators $g, h \in \mathbb{G} \setminus \{1\}$ whose relative discrete logarithm $\log_g h$ is unknown, and let $1 \le t < n/2$ with $n < q$. To share $s \in \mathbb{F}_q$, the dealer picks two random degree-$t$ polynomials $f(X) = s + \sum_{j=1}^t a_j X^j$ and $r(X) = r_0 + \sum_{j=1}^t b_j X^j$ in $\mathbb{F}_q[X]$, broadcasts Pedersen commitments $C_0 = g^s h^{r_0}$ and $C_j = g^{a_j} h^{b_j}$ ($1 \le j \le t$), and sends the share pair $(s_i, r_i) = (f(i), r(i))$ privately to $P_i$. Party $P_i$ verifies

$$
g^{s_i} h^{r_i} = \prod_{j=0}^t C_j^{i^j}.
$$

**Theorem (Pedersen).** For $t < n/2$:

1. (*Perfect secrecy*) For an honest dealer, the joint view of any coalition of at most $t$ corrupted parties during sharing is statistically identical for all secrets $s \in \mathbb{F}_q$.
2. (*Computational commitment/binding*) Assuming the discrete logarithm problem in $\mathbb{G}$ is hard, no PPT malicious dealer can cause two distinct honest reconstruction subsets of size $t + 1$ to recover different secrets.

## Proof sketch

For perfect secrecy, fix any secret $s$, any coalition $T$ of size $t$, and any candidate shares $\{(s_i, r_i)\}_{i \in T}$ and commitments $(C_0, \dots, C_t)$ consistent with the verification checks. For every $s' \in \mathbb{F}_q$, there is a unique pair of degree-$t$ polynomials $(f', r')$ matching $f'(0) = s'$, the coalition's shares on $T$, and the discrete-log relation $f'(X) + (\log_g h) r'(X) = \sum_{j=0}^t (\log_g C_j) X^j$, proving exact uniformity independent of $s$. For binding, if two valid polynomial pairs $(f, r) \ne (f', r')$ both match $(C_0, \dots, C_t)$, then at some coefficient index $j$, $g^{a_j} h^{b_j} = g^{a_j'} h^{b_j'}$ with $(a_j, b_j) \ne (a_j', b_j')$, immediately solving $\log_g h = (a_j - a_j')(b_j' - b_j)^{-1} \bmod q$.

## Depends on

- [Feldman's verifiable secret sharing scheme](feldman-verifiable-secret-sharing.md)
- [Pedersen commitment value](../../../signatures-and-commitments/commitment-schemes/pedersen-commitments-perfect-hiding-and-binding/commit-value.md)
- [Verifiable secret sharing](../verifiable-secret-sharing.md)

## Proof depends on

- [Feldman's verifiable secret sharing scheme](feldman-verifiable-secret-sharing.md)
- [Perfect hiding of Pedersen commitments](../../../signatures-and-commitments/commitment-schemes/pedersen-commitments-perfect-hiding-and-binding/perfectly-hiding.md)
- [Computational binding of Pedersen commitments from the discrete logarithm](../../../signatures-and-commitments/commitment-schemes/pedersen-commitments-perfect-hiding-and-binding/binding-advantage-le.md)
- [Linearity, multiplicativity and privacy of Shamir sharing](shamir-sharing-properties.md)

## Sources

- T. P. Pedersen, "Non-Interactive and Information-Theoretic Secure Verifiable Secret Sharing", *CRYPTO 1991*, LNCS 576, Section 4 ([DOI 10.1007/3-540-46766-1_9](https://doi.org/10.1007/3-540-46766-1_9)).
