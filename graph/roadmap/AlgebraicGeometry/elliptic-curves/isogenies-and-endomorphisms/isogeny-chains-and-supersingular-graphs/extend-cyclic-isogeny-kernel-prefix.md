# Extending a cyclic isogeny kernel by one step

Let $k$ be an algebraically closed field, let $\ell$ be a prime different from $\operatorname{char}(k)$, and let $m\ge 1$ be an integer. Let $E$ and $E'$ be elliptic curves over $k$ and let $P\in E(k)$ have order $\ell^m$. For $0\le j\le m$ put $H_j=\langle\ell^{m-j}P\rangle$. Fix an integer $i$ with $1\le i\le m$, and let $F\colon E\to E'$ be a separable isogeny with $\ker F=H_{i-1}$.

The subgroup $F(H_i)=\langle\ell^{m-i}F(P)\rangle$ of $E'(k)$ has order $\ell$. For every elliptic curve $E''$ over $k$ and every separable isogeny $\pi\colon E'\to E''$ with $\ker\pi=F(H_i)$, one has

$$
\deg\pi=\ell,\qquad \ker(\pi\circ F)=H_i.
$$

This includes $i=1$, when $H_{i-1}$ is trivial.

## Depends on

- [Isogeny of elliptic curves](../isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md)
- [The degree of an isogeny](../isogenies-of-elliptic-curves/degree.md)

## Proof depends on

- [The kernel of a nonzero isogeny has order its separable degree](../isogenies-of-elliptic-curves/kernel-order-equals-separable-degree.md)

## Expansion

The homomorphism $F$ sends the generator of $H_i$ to $\ell^{m-i}F(P)$. Its restriction to $H_i$ has kernel $H_{i-1}$. Since $|H_i|=\ell^i$ and $|H_{i-1}|=\ell^{i-1}$, the image has order $\ell$. This is the degree of any separable $\pi$ with that kernel. To check the composite kernel, take $Q\in E(k)$ with $\pi(F(Q))=0$. Then $F(Q)=F(R)$ for some $R\in H_i$, so $Q-R\in H_{i-1}\subseteq H_i$ and hence $Q\in H_i$. Conversely, $F$ sends every point of $H_i$ into $\ker\pi$.

## Sources

- Anamaria Costache, Brooke Feigon, Kristin Lauter, Maike Massierer, and Anna Puskás, “Ramanujan graphs in cryptography,” in *Research Directions in Number Theory (Women in Numbers IV)* (Springer, 2019), [arXiv:1806.05709v2](https://arxiv.org/pdf/1806.05709v2), §4, proof of Lemma 4.2 (p. 10, the order of the next kernel and the induction on the prefix kernel).
