# Multiplicative maps commute with iterated Frobenius

Let $R$ and $S$ be commutative semirings with identity and the same exponential characteristic $q$. Suppose $h:R\to S$ preserves multiplication and $1$; it need not preserve addition or $0$. Write $F_{R,n}$ and $F_{S,n}$ for the respective Frobenius iterates, that is, the $q^n$-power maps. Then for every $x\in R$ and $n\geq0$,

$$h(F_{R,n}(x))=F_{S,n}(h(x)).$$

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 0CC7](https://stacks.math.columbia.edu/tag/0CC7), proof of Lemma 33.36.2, for one Frobenius and a ring homomorphism in prime characteristic. The multiplicative-only hypothesis and general iterate are from the pinned statement.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MonoidHom.map_iterateFrobenius](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/CharP/Frobenius.lean#L84 "MonoidHom.map_iterateFrobenius").
