# A holomorphic right inverse of a covering map has closed image in the covering domain

**Lemma (Lebl, §10.2.3, proof of Corollary 10.2.15, p. 229).** Let $p:E\to B$ be a holomorphic covering map between plane domains, and let $g:B\to E$ be holomorphic with $p(g(b))=b$ for every $b\in B$. Then $g(B)$ is closed in $E$.

If $z=g(b)$ for some $b\in B$, then $g(p(z))=g(b)=z$. Conversely, if $z\in E$ and $g(p(z))=z$, then $z$ belongs to $g(B)$ because $p(z)\in B$. Thus

$$g(B)=\{z\in E:g(p(z))-z=0\}.$$

The function $z\mapsto g(p(z))-z$ is continuous from $E$ to $\mathbb{C}$, so its zero set is closed in $E$.

## Depends on

- [Holomorphic covering maps and universal covers of plane domains](holomorphic-covering-map.md)
- [Is Plane Domain](../../geometric-function-theory/univalent-functions/hayman-problem694-source-formulation/is-plane-domain.md)

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §10.2.3, proof of Corollary 10.2.15, p. 229.
