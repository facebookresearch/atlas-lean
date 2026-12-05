# Indexed coproducts

Let $\mathcal S$ have pullbacks and let $\mathcal C$ be an $\mathcal S$-indexed category.
It has **$\mathcal S$-indexed coproducts** if every reindexing
$f^*:\mathcal C_B\to\mathcal C_A$ for $f:A\to B$ has a left adjoint
$\Sigma_f:\mathcal C_A\to\mathcal C_B$, and these adjunctions satisfy Beck–Chevalley:
for every pullback square

$$
\begin{array}{ccc}
A'&\xrightarrow{u}&A\\
f'\downarrow&&\downarrow f\\
B'&\xrightarrow{v}&B,
\end{array}
$$

the canonical mate $\Sigma_{f'}u^*\to v^*\Sigma_f$ is invertible.
Its component at $X\in\mathcal C_A$ is obtained by applying the unit of
$\Sigma_f\dashv f^*$ to $X$, using the reindexing isomorphism
$u^*f^*\cong(f')^*v^*$, and applying the counit of
$\Sigma_{f'}\dashv(f')^*$. An arbitrary isomorphism between these functors does not
satisfy the definition.

These are dependent sums along **all** maps of the base, not only coproducts indexed by
external sets or sums along product projections.

## Depends on

- [Indexed category](indexed-category.md)
- [Adjunction](../../adjunctions-and-kan-extensions/adjunction.md)

## Proof depends on

## Sources

- B. Jacobs, *Categorical Logic and Type Theory*, North-Holland, 1999,
  Definition 1.9.4 (coproduct case), p. 97. [Book](https://www.cs.ru.nl/B.Jacobs/CLT/bookinfo.html).
