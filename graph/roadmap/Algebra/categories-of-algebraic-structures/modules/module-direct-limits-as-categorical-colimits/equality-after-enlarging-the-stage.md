# Equal tensors agree at one common finitely generated stage

Let $R$ be a commutative semiring with identity and let $M,N$ be $R$-semimodules. For subsemimodules $P\subseteq Q\subseteq M$, write $j_{PQ}:P\otimes_R N\to Q\otimes_R N$ for the map induced by inclusion in the first factor. Use $j_{PM}$ for the map to $M\otimes_R N$.

Take finitely generated subsemimodules $P,P'\subseteq M$ and elements $t\in P\otimes_R N$, $t'\in P'\otimes_R N$. If $j_{PM}(t)=j_{P'M}(t')$, there is a finitely generated $Q\subseteq M$ containing both $P$ and $P'$ such that

$$j_{PQ}(t)=j_{P'Q}(t')\quad\text{in }Q\otimes_R N.$$

No injectivity of the maps after tensoring is assumed. The conclusion allows an enlargement even when the two representatives start at the same stage.

## Related results

- [The tensor product as a direct limit over finitely generated subsemimodules](tensor-product-as-a-direct-limit.md)
- [Every tensor has a representative in a finitely generated first factor](representing-a-tensor-at-one-stage.md)

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Corollary (7.8)(2), pp. 43–44, for equality at a common stage in a filtered direct limit of ordinary modules; Corollary (8.13), p. 51, for tensoring over rings. The stated semiring generality is from the pinned theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [TensorProduct.eq_of_fg_of_subtype_eq'](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/TensorProduct/DirectLimitFG.lean#L224 "TensorProduct.eq_of_fg_of_subtype_eq'").
