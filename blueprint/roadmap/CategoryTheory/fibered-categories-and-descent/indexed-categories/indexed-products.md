# Indexed products

Let $\mathcal S$ have pullbacks and let $\mathcal C$ be an $\mathcal S$-indexed category.
It has **$\mathcal S$-indexed products** if every reindexing
$f^*:\mathcal C_B\to\mathcal C_A$ for $f:A\to B$ has a right adjoint
$\Pi_f:\mathcal C_A\to\mathcal C_B$, and these adjunctions satisfy Beck–Chevalley:
for every pullback square with $u:A'\to A$, $v:B'\to B$, $f':A'\to B'$ and $f:A\to B$,
the canonical right-adjoint mate

$$
v^*\Pi_f\longrightarrow\Pi_{f'}u^*
$$

of $u^*f^*\cong(f')^*v^*$ is invertible. The comparison is determined by the units and
counits of the displayed adjunctions, not an arbitrary isomorphism between the functors.
Products along all maps of the base are required; products only along cartesian projections
are the distinct, weaker notion of simple products.

## Depends on

- [Indexed category](indexed-category.md)
- [Adjunction](../../adjunctions-and-kan-extensions/adjunction.md)

## Proof depends on

## Sources

- B. Jacobs, *Categorical Logic and Type Theory*, North-Holland, 1999,
  Definition 1.9.4 (product case), p. 97, and the distinction from simple products in
  §§1.9.1–1.9.4. [Book](https://www.cs.ru.nl/B.Jacobs/CLT/bookinfo.html).
