# Z-relations and delta rules for incremental maintenance

A $\mathbb{Z}$-relation is a finitely supported function from tuples to $\mathbb{Z}$. Under pointwise
addition $\mathbb{Z}$-relations form an abelian group; bags and sets embed as $\mathbb{Z}$-relations with
nonnegative, respectively $\{0,1\}$-valued, multiplicities. Selection and projection are linear
(group homomorphisms), so for such an operator $Q$ and a change $\Delta R$,
$Q(R + \Delta R) - Q(R) = Q(\Delta R)$. Union, which adds multiplicities, is linear in the pair of its arguments:
$(R + \Delta R) \cup (R' + \Delta R') - R \cup R' = \Delta R \cup \Delta R'$. Natural join is bilinear:

$$(R + \Delta R) \bowtie (S + \Delta S) - R \bowtie S = \Delta R \bowtie S + R \bowtie \Delta S + \Delta R \bowtie \Delta S.$$

On a heading that admits at least one tuple, duplicate elimination is not additive.

## Sources

- M. Budiu, F. McSherry, L. Ryzhyk and V. Tannen, *DBSP: Automatic incremental view maintenance for rich query languages*, VLDB 2023, arXiv:2203.16684, §4.1 and Definition 4.3. <https://arxiv.org/pdf/2203.16684>
