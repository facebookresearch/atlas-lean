# Signed change of a time-varying relation equals Istream minus Dstream

Let $R$ be a [time-varying relation](streams-and-time-varying-relations.md) over a finite schema $U$
on the time domain $\mathbb{N}$, and let $R_{\mathrm{prev}}(\tau)$ denote the empty bag relation
$0$ when $\tau = 0$ and $R(\tau - 1)$ when $\tau \ge 1$. Embed finite bag relations on $U$ into
[$\mathbb{Z}$-relations](../provenance-and-incremental-maintenance/z-relations-and-delta-rules-for-incremental-maintenance.md)
on $U$ by viewing each natural-number multiplicity in $\mathbb{Z}$.

For every instant $\tau \in \mathbb{N}$, the signed change (discrete derivative)
$R(\tau) - R_{\mathrm{prev}}(\tau)$ as a $\mathbb{Z}$-relation equals the $\mathbb{Z}$-relation
difference of $\mathrm{Istream}(R)$ at $\tau$ and $\mathrm{Dstream}(R)$ at $\tau$ (from
[Relation-to-stream operators (Istream, Dstream, Rstream)](relation-to-stream-operators.md)): for
every tuple $s \in \operatorname{Tup}(U)$,

$$R(\tau)(s) - R_{\mathrm{prev}}(\tau)(s) = m_{\mathrm{Istream}(R)}(s, \tau) - m_{\mathrm{Dstream}(R)}(s, \tau)$$

in $\mathbb{Z}$.

## Depends on

- [Streams and time-varying relations](streams-and-time-varying-relations.md)
- [Relation-to-stream operators (Istream, Dstream, Rstream)](relation-to-stream-operators.md)
- [Z-relations and delta rules for incremental maintenance](../provenance-and-incremental-maintenance/z-relations-and-delta-rules-for-incremental-maintenance.md)

## Proof depends on

- [Relation-to-stream operators (Istream, Dstream, Rstream)](relation-to-stream-operators.md), for
  the multiplicity formulas $\max(0, \pm x)$
- [Z-relations and delta rules for incremental maintenance](../provenance-and-incremental-maintenance/z-relations-and-delta-rules-for-incremental-maintenance.md),
  for pointwise subtraction of $\mathbb{Z}$-relations

The pointwise integer step $x = x^+ - x^-$ in $\mathbb{Z}$ uses pinned Mathlib's
`posPart_sub_negPart` (`Mathlib/Algebra/Order/Group/PosPart.lean`).

## Sources

- A. Arasu, S. Babu and J. Widom, *The CQL continuous query language: semantic foundations and query
  execution*, The VLDB Journal 15(2) (2006), 121–142, §6.3 (p. 128, definitions of $\mathrm{Istream}$
  and $\mathrm{Dstream}$ via bag difference with $R(-1) = \emptyset$),
  doi:10.1007/s00778-004-0147-z.
  <https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/cql.pdf>
- M. Budiu, T. Chajed, F. McSherry, L. Ryzhyk and V. Tannen, *DBSP: Automatic Incremental View
  Maintenance for Rich Query Languages*, PVLDB 16(7) (2023), 1601–1614, §2.2.1 (Definition 2.5,
  p. 1603), §2.3 (Definition 2.15, p. 1604, discrete stream differentiation) and §4.1
  (Definition 4.2, pp. 1604–1605, $\mathbb{Z}$-sets and embedding of bags),
  doi:10.14778/3587136.3587137. <https://www.vldb.org/pvldb/vol16/p1601-budiu.pdf>
- T. Griffin and L. Libkin, *Incremental maintenance of views with duplicates*, Proceedings of the
  1995 ACM SIGMOD International Conference on Management of Data (SIGMOD '95), 328–339, §2.1
  (bag difference $\mathbin{\dot{-}}$) and §2.3 (strongly minimal bag change pair),
  doi:10.1145/223784.223849. <https://homepages.inf.ed.ac.uk/libkin/papers/sigmod95.pdf>
- Pinned Mathlib (`leanprover-community/mathlib4`, commit
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), `Mathlib/Algebra/Order/Group/PosPart.lean`,
  `posPart_sub_negPart` (line 146, additive form of `oneLePart_div_leOnePart`: $x^+ - x^- = x$ in a
  lattice-ordered abelian group, applied pointwise in $\mathbb{Z}$ to
  $x = R(\tau)(s) - R_{\mathrm{prev}}(\tau)(s)$).
  <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/PosPart.lean#L146>
