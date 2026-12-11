# k-regular sequences over a ring

A sequence with entries in a commutative ring $R$ is $k$-regular over $R$ when the $R$-module spanned by its $k$-kernel is finitely generated; over a field this means the span is [finite-dimensional](is-kregular-sequence-over-iff-finite-dim.md), equivalently the sequence has a [linear representation by matrices over $R$](is-kregular-sequence-over-iff-has-klinea.md).

Let $k\ge2$ be an integer and let $R$ be a [commutative ring with identity](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md). The sequences $(f(n))_{n\ge0}$ with $f(n)\in R$ form an $R$-module under termwise addition and scalar multiplication. The *$k$-kernel* of $f$ is the set of sequences

$$
\{(f(k^en+i))_{n\ge0} : e\ge0,\ 0\le i<k^e\},
$$

and $f$ is *$k$-regular over $R$* if the $R$-submodule spanned by its $k$-kernel is [finitely generated](../../../../RingTheory/modules/finitely-generated-module.md). For $R=\mathbb Z$ this is the notion of the [$k$-regular sequence](is-kregular-sequence.md) page. When $R$ is a field, $f$ is $k$-regular over $R$ exactly when that span is [a finite-dimensional vector space](is-kregular-sequence-over-iff-finite-dim.md), and exactly when $f$ has a [*linear representation over $R$*](is-kregular-sequence-over-iff-has-klinea.md): a row vector $v$, a column vector $w$ and square matrices $M_0,\dots,M_{k-1}$, all with entries in $R$ and of matching sizes, such that

$$
f(n)=vM_{n_0}\cdots M_{n_{s-1}}w\qquad\text{for all }n\ge0,
$$

where $n_{s-1}\cdots n_0$ is the base-$k$ expansion of $n$ (empty for $n=0$, the empty product being the identity matrix).

## Sources

- Daniel Krenn and Jeffrey Shallit, "Decidability and $k$-regular sequences", *Theoretical Computer Science* 907:34–44, 2022, doi:[10.1016/j.tcs.2022.01.018](https://doi.org/10.1016/j.tcs.2022.01.018); read in arXiv:2005.09507v2, whose numbering is used here: Section 1 (the $k$-kernel and the definition of $k$-regular sequences by a finitely generated module) and Section 1.4 (linear representations, citing Theorem 2.2 of Allouche and Shallit).
- Jean-Paul Allouche and Jeffrey Shallit, "The ring of $k$-regular sequences", *Theoretical Computer Science* 98(2):163–197, 1992, Theorem 2.2 (linear representations), as cited in the source above; not read here.
