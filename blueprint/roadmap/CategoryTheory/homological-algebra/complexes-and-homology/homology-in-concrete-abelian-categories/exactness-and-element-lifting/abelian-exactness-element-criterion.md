# Concrete exactness as element lifting

For a short complex $A\xrightarrow f B\xrightarrow g C$ of abelian groups, native exactness is equivalent to: every $b\in B$ with $g(b)=0$ has an $a\in A$ with $f(a)=b$. Equivalently, $\operatorname{im}f=\ker g$, with the specified additive maps.

## Sources

- [Fixed native construction or theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/ShortComplex/Ab.lean#L105), `CategoryTheory.ShortComplex.ab_exact_iff`, with the complete surrounding signature guards.
