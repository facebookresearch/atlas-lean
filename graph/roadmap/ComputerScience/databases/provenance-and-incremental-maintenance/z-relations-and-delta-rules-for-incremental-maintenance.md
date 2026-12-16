# Z-relations and delta rules for incremental maintenance

A $\mathbb{Z}$-relation is a [$K$-relation](k-relations-and-positive-relational-algebra-over-a-semiring.md) with
coefficients in $\mathbb{Z}$: a finitely supported function from tuples to $\mathbb{Z}$. Under pointwise addition
$\mathbb{Z}$-relations form an abelian group; bags ($\mathbb{N}$-relations) and finite sets of tuples embed onto exactly
the $\mathbb{Z}$-relations with nonnegative, respectively $\{0,1\}$-valued, multiplicities. Selection and projection
are linear (group homomorphisms), so for such an operator $Q$ and a change $\Delta R$, $Q(R + \Delta R) - Q(R) = Q(\Delta R)$.
Union here is pointwise addition of multiplicities (additive union), so for inputs $R$ and $R'$ with changes $\Delta R$ and
$\Delta R'$ its change is $\Delta R + \Delta R'$; the SQL set union, which applies duplicate elimination to that sum, is
not linear. Natural join is bilinear:

$$(R + \Delta R) \bowtie (S + \Delta S) - R \bowtie S = \Delta R \bowtie S + R \bowtie \Delta S + \Delta R \bowtie \Delta S.$$

Duplicate elimination, which gives multiplicity $1$ to the tuples of positive multiplicity and $0$ to all others, is not
linear on any heading with a tuple.

## Sources

- M. Budiu, F. McSherry, L. Ryzhyk and V. Tannen, *DBSP: Automatic incremental view maintenance for rich query languages*, arXiv:2203.16684v1 (2022): §4.1, Definitions 4.1 to 4.3, p. 5 ($\mathbb{Z}$-relations, sets, bags, duplicate elimination); §3, Theorems 3.3 and 3.4, p. 4 (incremental forms of linear and bilinear operators); §4.2, Table 1 and the text after it, p. 6, and §4.5, p. 7 (linearity of selection, projection and additive union, bilinearity of join, duplicate elimination not linear). <https://arxiv.org/abs/2203.16684v1>
- The exact images of the two embeddings, and the failure of linearity of duplicate elimination on every heading with a tuple, are derived here; proved in the linked Lean declaration.
