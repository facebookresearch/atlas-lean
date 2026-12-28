# The variety of actions of a finitely presented group has the restricted Burnside property exactly when the group has finitely many finite quotients

A finite presentation of a group gives finitely many identities in unary operation symbols, and the variety they define has only finitely many finite algebras with $n$ generators for every $n$ if and only if the group has only finitely many finite quotients.

Let $X$ be a finite set and $R$ a finite set of words in the letters $x$ and $x^{-1}$ for $x \in X$, and let $G = \langle X \mid R \rangle$ be the group they [present](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/presented-group.md). Let $\tau_X$ be the [finite type](algebras-of-a-finite-type.md) with two operation symbols $f_x$ and $\bar f_x$ of arity $1$ for each $x \in X$ and no others. For a word $w = y_1 y_2 \cdots y_k$ and a term $s$ let $w(s)$ be the term $h_1(h_2(\cdots h_k(s) \cdots))$, where $h_i$ is $f_x$ if $y_i = x$ and $\bar f_x$ if $y_i = x^{-1}$; for the empty word $w(s) = s$. With $v$ a variable, let $\Sigma_{X,R}$ be the finite set of identities

$$
f_x(\bar f_x(v)) \approx v, \qquad \bar f_x(f_x(v)) \approx v \quad (x \in X), \qquad r(v) \approx v \quad (r \in R),
$$

and let $\mathcal{V}_{X,R}$ be the [variety](varieties-of-algebras.md) of type $\tau_X$ defined by $\Sigma_{X,R}$.

**Theorem.** The following are equivalent:

1. for every $n \ge 1$ there are, up to isomorphism, only finitely many finite algebras in $\mathcal{V}_{X,R}$ with $n$ generators;
2. $G$ has, up to isomorphism, only finitely many finite quotient groups.

The type $\tau_X$ and the set $\Sigma_{X,R}$ are written down directly from $X$ and $R$, so $(X, R) \mapsto (\tau_X, \Sigma_{X,R})$ is computable. In 1, an algebra has $n$ generators when some $n$ elements of it, not necessarily distinct, lie together in no proper subalgebra.

## Expansion

A good expansion adds and links pages for:

- the identification of $\mathcal{V}_{X,R}$ with the nonempty sets on which $G$ acts, in which isomorphisms are the $G$-equivariant bijections and the least
  subalgebra containing given elements is the union of their orbits;
- the equivalence, for a finitely generated group, of having only finitely many finite quotients up to isomorphism, only finitely many normal subgroups of
  finite index, and only finitely many subgroups of finite index.

## Depends on

- [Algebras of a finite type](algebras-of-a-finite-type.md)
- [Terms of a first-order language](terms-of-a-first-order-language.md)
- [Equational consequence and E-algebras](../../../Logic/first-order-logic/equational-logic/equational-consequence-and-e-algebras.md)
- [Varieties of algebras](varieties-of-algebras.md)
- [Group given by generators and relations](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/presented-group.md)
- [Quotient group by a normal subgroup](../../../GroupTheory/group-basics/quotient-group.md)

## Proof depends on

- [Homomorphisms out of a presented group (von Dyck's theorem)](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/universal-property-of-presented-groups.md)
- [A group action is a homomorphism to the symmetric group](../../../GroupTheory/permutation-groups/group-actions/action-as-homomorphism-to-symmetric-group.md)
- [The orbits of a group action partition the set acted on](../../../GroupTheory/permutation-groups/group-actions/orbits-partition.md)
- [An orbit is in bijection with the cosets of the stabilizer](../../../GroupTheory/permutation-groups/group-actions/orbit-in-bijection-with-cosets-of-stabilizer.md)
- [Stabilizers of points in one orbit are conjugate](../../../GroupTheory/permutation-groups/group-actions/stabilizers-in-one-orbit-are-conjugate.md)
- [A subgroup of finite index contains a normal subgroup of finite index](../../../GroupTheory/permutation-groups/group-actions/finite-index-subgroup-contains-normal-subgroup-of-finite-index.md)

## Sources

The main result is derived here. The definition of the restricted Burnside property is that of the first source; the second is cited there for a reduction from finitely presented groups to finite sets of identities, which may differ from this one.

- Mark Sapir, *Minsky machines and algorithmic problems*, in: Fields of Logic and Computation II, Lecture Notes in Computer Science 9300, Springer, 2015, pp. 273–292, https://doi.org/10.1007/978-3-319-23534-9_17; Section 6 of arXiv:1504.07736v1, around Theorem 6.7 (not read; unverified).
- Mark V. Sapir, *Combinatorial algebra: syntax and semantics*, Springer Monographs in Mathematics, Springer, Cham, 2014, https://doi.org/10.1007/978-3-319-08031-4 (not read; unverified).
