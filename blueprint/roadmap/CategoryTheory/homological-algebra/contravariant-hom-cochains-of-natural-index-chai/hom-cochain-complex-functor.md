# Hom Cochain Complex Functor

Let $C$ be preadditive, with object universe $u$ and morphism universe $v$, and let $G\in C$. The existing native contravariant functor on nonnegative chain complexes has degree-$n$ group $\operatorname{Hom}_C(K_n,G)$ in $\mathrm{Ab}_v$. Its coboundary sends $\varphi$ to $\varphi\circ d_{n+1}$, and a chain map $f:K\to L$ induces the cochain map from $\operatorname{Hom}(L,G)$ to $\operatorname{Hom}(K,G)$ by precomposition with $f_n$. This is the positive opposite-complex/additive-Yoneda model.

## Sources

- [Checked native definition and complete guards](https://github.com/facebookresearch/atlas-lean/blob/fa05a3312853bb4da271e6710e5ed66a2e498928/MathlibExt/Algebra/Homology/HomCochainComplex.lean#L48), `HomologicalComplex.homCochainComplexFunctor`.
