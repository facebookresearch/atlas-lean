# Independence over the relative algebraic closure

Let $E/F$ be a field extension and $(x_i)_{i\in I}$ an algebraically independent family in $E$ over $F$. Let $L$ be the subfield of $E$ consisting of all elements algebraic over $F$. Then $(x_i)_{i\in I}$ is algebraically independent over $L$: evaluation at this same family gives an injection $L[X_i\mid i\in I]\to E$. Here $L$ is taken inside $E$; no embedding of an algebraic closure of $F$ into $E$ is assumed.

## Sources

- J.-H. Evertse, [*Transcendence results*](https://pub.math.leidenuniv.nl/~evertsejh/dio12-4.pdf), Chapter 4, author’s PDF of 27 March 2012, Lemma 4.1(ii), p. 41, for finite families and precisely this relative closure; the pinned implication permits any index set.
- The Stacks Project, *Fields*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Definition 9.26.1, Tag 030E](https://stacks.math.columbia.edu/tag/030E), parts (1) and (4), for the polynomial-evaluation convention over fields.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [AlgebraicIndependent.algebraicClosure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AlgebraicIndependent/AlgebraicClosure.lean#L75 "AlgebraicIndependent.algebraicClosure").
