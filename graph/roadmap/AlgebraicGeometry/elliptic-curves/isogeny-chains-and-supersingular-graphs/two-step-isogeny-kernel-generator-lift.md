# Lifting a kernel generator through two non-backtracking steps

Let $k$ be an algebraically closed field and $\ell$ a prime different from $\operatorname{char}k$. Let $E_0,E_1,E_2$ be elliptic curves over $k$, meaning smooth projective curves of genus one with chosen identity points. Suppose $\alpha\colon E_0\to E_1$ and $\beta\colon E_1\to E_2$ form a chain without backtracking and are separable isogenies of degree $\ell$, meaning surjective morphisms respecting the group laws and inducing separable extensions of function fields of degree $\ell$. For every generator $P\in E_1(k)$ of the kernel of $\beta$ on $k$-points, there is a point $R\in E_0(k)$ of order $\ell^2$ with $\alpha(R)=P$ such that $R$ generates the kernel of $\beta\circ\alpha$ on $k$-points.

## Depends on

- [Chain of isogenies without backtracking](isogeny-chain-without-backtracking.md)

## Proof depends on

- [A separable isogeny of prime degree is cyclic](prime-degree-separable-isogeny-is-cyclic.md)
- [Degrees of isogenies multiply under composition](../isogenies-of-elliptic-curves/degree-is-multiplicative.md)
- [The kernel of a nonzero isogeny has order its separable degree](../isogenies-of-elliptic-curves/kernel-order-equals-separable-degree.md)
- [Existence and uniqueness of the dual isogeny](../isogenies-of-elliptic-curves/dual-isogeny.md)
- [Every finite subgroup is the kernel of a separable isogeny](../isogenies-of-elliptic-curves/separable-isogeny-with-prescribed-kernel.md)

## Sources

- Anamaria Costache, Brooke Feigon, Kristin Lauter, Maike Massierer and Anna Puskás, "Ramanujan graphs in cryptography", in Research Directions in Number Theory (Women in Numbers IV), Association for Women in Mathematics Series 19, Springer (2019), 1–40, doi:10.1007/978-3-030-19478-9_1; arXiv:1806.05709v2, Section 4, proof of Lemma 4.4, p. 11.
