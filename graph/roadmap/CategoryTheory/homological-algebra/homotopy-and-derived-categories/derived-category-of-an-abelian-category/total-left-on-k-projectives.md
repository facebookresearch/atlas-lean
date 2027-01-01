# Total left derivation on K-projective models

Start with module categories $\mathcal A,\mathcal B$ over rings. For an additive functor
$F:\mathcal A\to\mathcal B$, write $F^\bullet$ for termwise application and $Q$ with a
subscript for localization of integer cochain complexes at quasi-isomorphisms.
The comparison to construct for a functor $\mathbf L F:D(\mathcal A)\to D(\mathcal B)$ is

$$
\epsilon_F:(\mathbf L F)Q_{\mathcal A}\longrightarrow Q_{\mathcal B} F^\bullet.
$$

## Expansion

1. For each $X$ use a K-projective replacement $p:P\to X$. Lift derived morphisms to
   homotopy classes between the models and check identities, composition and change
   of model. Prove that $F^\bullet$ sends homotopic maps to homotopic maps.
2. Prove that the comparison is universal among transformations with this target
   from functors factoring through $Q_{\mathcal A}$. Show that its component at $P$
   is invertible and identify $(\mathbf L F)(Q_{\mathcal A}X)$ with
   $Q_{\mathcal B}(F^\bullet P)$ via the inverse of $(\mathbf L F)(Q_{\mathcal A}p)$
   followed by $\epsilon_F(P)$.
3. For an object $M$ in degree zero and $n\geq 0$, compare
   $H^{-n}((\mathbf L F)(M[0]))$ naturally with $L_nF(M)$, putting degree $n$ of
   a projective chain resolution in cochain degree $-n$. Include degree zero and
   its map to $F(M)$ without requiring that map to be invertible.
4. For other abelian categories retain chosen derived categories and availability of
   K-projective replacements for all inputs; require ordinary projective resolutions
   for the degreewise comparison.

## Depends on

- [Additive functors](../../../additive-and-abelian-categories/additive-and-linear-functors/additive-functors/statement.md)
- [Cochain complexes](../../complexes-and-homology/cochain-complex.md)
- [Quasi-isomorphisms](../../complexes-and-homology/homology-sequences-and-functoriality/quasi-isomorphisms-of-complexes/statement.md)
- [The derived category](derived-category.md)
- [The K-projective condition](../homotopy-category-of-complexes/homotopically-projective-complexes/the-k-projective-condition.md)
- [Left derivation along a localization](../../resolutions-and-derived-functors/total-derived-functors/left-derivation-along-a-localization/statement.md)
- [Degreewise left derivation](degreewise-left-derivation.md)

## Proof depends on

- [K-projective replacements of module complexes](unbounded-projective-replacements.md)
- [Maps out of a K-projective complex](maps-from-k-projectives.md)
- [Homotopy equivalences between projective models](quasi-isomorphisms-of-k-projectives.md)
- [Bounded-above complexes of projectives](bounded-above-projectives.md)
- [Homotopy equivalence](../homotopy-category-of-complexes/chain-homotopy-equivalence.md)

## Sources

- For the universal property: the mathlib Community, *mathlib4* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`CategoryTheory.Functor.IsLeftDerivedFunctor`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/Derived/LeftDerived.lean#L50).
- Further reading: Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, [The Derived Category](https://doi.org/10.1017/CBO9781139644136) (not read; unverified).
- Further reading: Sergei I. Gelfand and Yuri I. Manin, *Methods of Homological Algebra*, second edition, Springer, 2003, [Introduction to Homotopic Algebra](https://doi.org/10.1007/978-3-662-12492-5_5) (not read; unverified).
