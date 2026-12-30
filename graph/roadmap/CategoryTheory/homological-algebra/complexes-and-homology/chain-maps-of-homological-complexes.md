# Chain maps and morphisms of homological complexes

Let $A$ and $B$ be chain complexes of left modules over a ring $R$ with identity. Each complex $X$ consists of modules $X_n$ for $n\in\mathbb Z$ and linear maps $d^X_n\colon X_n\to X_{n-1}$ with $d^X_{n-1}\circ d^X_n=0$. A **chain map** $f\colon A\to B$ consists of $R$-linear maps $f_n\colon A_n\to B_n$ such that, for every integer $n$,

$$
d^B_n\circ f_n=f_{n-1}\circ d^A_n.
$$

More generally, let $V$ be a category with zero morphisms, $I$ an index set and $c$ a relation on $I$ allowing at most one successor and at most one predecessor per index. A complex $X$ of shape $c$ has objects $X_i$ and arrows $d^X_{ij}\colon X_i\to X_j$ for $i,j\in I$. The arrows vanish unless $c(i,j)$, and $d^X_{jk}\circ d^X_{ij}=0$ for all $i,j,k\in I$. For two such complexes $A,B$, a morphism $f\colon A\to B$ is a family $f_i\colon A_i\to B_i$ satisfying

$$
d^B_{ij}\circ f_i=f_j\circ d^A_{ij}\qquad\text{whenever }c(i,j).
$$

For the module case above, $I=\mathbb Z$ and $c(i,j)$ means $j+1=i$.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`HomologicalComplex.Hom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/HomologicalComplex.lean#L217-L219 "HomologicalComplex.Hom") for the components and commutation law; [`ComplexShape`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/ComplexShape.lean#L62-L69 "ComplexShape") and [`HomologicalComplex`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/HomologicalComplex.lean#L59-L63 "HomologicalComplex") for the source and target data.
- At the same revision, [`ChainComplex`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/HomologicalComplex.lean#L148-L152 "ChainComplex"), [`ChainComplex.of`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/HomologicalComplex.lean#L630-L648 "ChainComplex.of") and [`ChainComplex.ofHom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/HomologicalComplex.lean#L664-L671 "ChainComplex.ofHom") give the downward indexing and adjacent differentials. For modules and their linear maps see [`ModuleCat`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/ModuleCat/Basic.lean#L59-L64 "ModuleCat") and [`ModuleCat.Hom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/ModuleCat/Basic.lean#L97-L100 "ModuleCat.Hom").
