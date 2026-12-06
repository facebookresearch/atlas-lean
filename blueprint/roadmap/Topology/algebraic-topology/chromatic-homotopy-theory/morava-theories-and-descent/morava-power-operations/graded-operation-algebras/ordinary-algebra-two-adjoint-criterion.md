# The two-adjoint criterion for ordinary algebra categories

Let $S$ and $T$ be monads on a locally presentable ordinary category $\mathcal C$, and suppose both preserve filtered colimits. A functor

$$F:\operatorname{Alg}_T(\mathcal C)\longrightarrow\operatorname{Alg}_S(\mathcal C)$$

has both adjoints if it preserves small limits and small colimits.

## Proof sketch

The Eilenberg–Moore category of an accessible monad on a locally presentable category is locally presentable. This applies to both monads since filtered-colimit preservation implies accessibility. A colimit-preserving functor between locally presentable categories has a right adjoint. Since the same functor preserves filtered colimits, it is accessible; together with limit preservation this gives the left adjoint by the locally presentable adjoint functor theorem.

## Depends on

- [Adjunction between functors](../../../../../../CategoryTheory/adjunctions-and-kan-extensions/adjunction.md)

## Sources

- J. Adámek and J. Rosický, *Locally Presentable and Accessible Categories*, London Mathematical Society Lecture Note Series 189, Cambridge University Press, 1994. — [book edition](https://doi.org/10.1017/CBO9780511600579), Theorem 1.66 and Remark 2.78 on accessible monads.
- C. Rezk, *The congruence criterion for power operations in Morava E-theory*, Homology, Homotopy and Applications 11(2) (2009), 327–379. — [journal edition](https://doi.org/10.4310/HHA.2009.v11.n2.a16), proofs of Propositions 4.12 and 7.18, pp. 347–348 and 362, for the applications to the ordinary coefficient and operation-algebra categories.
