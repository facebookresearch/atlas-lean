# Non-isomorphic simple modules stay apart after extension of scalars

Let `A` be an algebra
over a field `k`, `S` and `S'` two non-isomorphic simple `A`-modules of finite dimension over `k`,
and `K` a commutative `k`-algebra, for example an extension field of `k`. Let `T` be a
`K ⊗[k] A`-module that is a quotient both of a submodule `Q` of `K ⊗[k] S` and of a submodule `Q'`
of `K ⊗[k] S'`, that is, a subquotient of both. Then `T = 0`. So `K ⊗[k] S` and `K ⊗[k] S'` have
no composition factor in common.

The proof takes `a ∈ A` acting as the identity on `S` and as `0` on `S'`
(`IsSimpleModule.exists_smul_eq_self_and_smul_eq_zero`); then `1 ⊗ a` acts as the identity on
`K ⊗[k] S` and as `0` on `K ⊗[k] S'`, hence both as the identity and as `0` on `T`, the argument of
`Submodule.subsingleton_of_linearEquiv_of_smul_eq_self_of_smul_eq_zero`.

## Sources

- G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008, version of 13 February 2012, Lemma 2.2.6, p. 28, which takes `K` a field extension of `k` and assumes `K ⊗[k] S` and `K ⊗[k] S'` semisimple.
