# A backtrack kills the source's prime torsion

Let $k$ be an algebraically closed field, let $\ell$ be a prime different from $\operatorname{char}(k)$, and let $m\ge 2$ be an integer. Let $E_0,\ldots,E_m$ be elliptic curves over $k$ and let $\varphi_i\colon E_{i-1}\to E_i$ be separable isogenies of degree $\ell$ for $1\le i\le m$. If the chain has a [backtrack](isogeny-chain-without-backtracking.md), then

$$
E_0[\ell]\subseteq\ker(\varphi_m\circ\cdots\circ\varphi_1),
$$

where $E_0[\ell]=\{Q\in E_0(k):\ell Q=0\}$ is the subgroup of points killed by multiplication by $\ell$.

## Depends on

- [Isogeny of elliptic curves](../isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md)
- [Chain of isogenies without backtracking](isogeny-chain-without-backtracking.md)

## Proof depends on

- [Existence and uniqueness of the dual isogeny](../isogenies-of-elliptic-curves/dual-isogeny.md)

## Expansion

Write $F_0=\operatorname{id}_{E_0}$ and $F_j=\varphi_j\circ\cdots\circ\varphi_1$ for $1\le j\le m$. A backtrack at an index $1\le i<m$ gives an isomorphism of elliptic curves $u\colon E_{i-1}\to E_{i+1}$ with $\varphi_{i+1}=u\circ\widehat{\varphi_i}$, where $\widehat{\varphi_i}$ is the dual isogeny. For an elliptic curve $C$, write $[\ell]_C$ for multiplication by $\ell$ on $C$. The dual-isogeny identity and the fact that isogenies are group homomorphisms give

$$
F_{i+1}=u\circ[\ell]_{E_{i-1}}\circ F_{i-1}=u\circ F_{i-1}\circ[\ell]_{E_0}.
$$

Thus $F_{i+1}$ kills every point of $E_0[\ell]$, and so does $F_m$. The same argument covers $i=1$ by using $F_0$ and $i=m-1$ by taking $F_{i+1}=F_m$.

## Sources

- Anamaria Costache, Brooke Feigon, Kristin Lauter, Maike Massierer, and Anna Puskás, “Ramanujan graphs in cryptography,” in *Research Directions in Number Theory (Women in Numbers IV)* (Springer, 2019), [arXiv:1806.05709v2](https://arxiv.org/pdf/1806.05709v2), §4, Definition 4.1 (p. 10) and the final paragraph of the proof of Lemma 4.2 (pp. 10–11).
