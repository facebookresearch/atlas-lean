# Homomorphisms commute with the values of terms

Let $L$ be a first-order language, let $M$ and $N$ be $L$-structures, and let $g \colon M \to N$ be a homomorphism of $L$-structures: for every $n$-ary function symbol $f$ and all $x_1, \dots, x_n \in M$, $g(f^M(x_1, \dots, x_n)) = f^N(g(x_1), \dots, g(x_n))$, and for every $n$-ary relation symbol $R$, if $R^M(x_1, \dots, x_n)$ then $R^N(g(x_1), \dots, g(x_n))$. Then for every [term](terms-of-a-first-order-language.md) $t$ of $L$ over a set of variables $\alpha$ and every assignment $v \colon \alpha \to M$,

$$
t^N[g \circ v] = g\bigl(t^M[v]\bigr),
$$

where $t^M[v]$ is the [value](evaluation-of-first-order-terms.md) of $t$ in $M$ under $v$. The declaration states this for every map $g$ in a type $F$ of maps from $M$ to $N$ whose members are all homomorphisms of $L$-structures (an instance of `HomClass L F M N`).

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: `FirstOrder.Language.HomClass.realize_term`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Semantics.lean#L229, and `FirstOrder.Language.HomClass`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Basic.lean#L243-L246.
- S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in Mathematics 78, Springer, 1981, [doi:10.1007/978-1-4613-8130-3](https://doi.org/10.1007/978-1-4613-8130-3); read in the authors' [Millennium Edition (2012 update)](https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra2012.pdf), whose page numbers are used: Chapter II, §10, Theorem 10.3(b), pp. 63–64 (the same statement for algebras).
