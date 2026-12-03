# The object of nilpotent infinitesimals

Let $\mathcal E$ be a topos and let $R$ be a commutative ring object. The object of **nilpotent
infinitesimals** is the union of subobjects

$$
D_\infty=\bigcup_{k\geq1}D_k\;=\;\{x\in R\mid x\text{ is nilpotent}\}\subseteq R,
\qquad D_k=\{x\in R\mid x^{k+1}=0\},
$$

and $D_\infty^{\,n}\subseteq R^n$ is its $n$-fold power. Since a union of subobjects is preserved by
pullback in a topos, $D_\infty^{\,n}=\bigcup_k (D_k)^n$. Unions of subobjects, and their exactness
properties, are what require $\mathcal E$ to be a topos here rather than a cartesian category with
finite limits.

## Depends on

- [The objects D_k, D(n) and D_k(n)](../higher-order-infinitesimals-and-taylor-formulae/higher-order-infinitesimals.md)
- [Elementary topos](../../../../CategoryTheory/topos-theory/elementary-toposes/is-topos.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.5, the definition of $D_\infty$ after Theorem 5.2, and the proof of Theorem 5.3
  ($D_\infty^n=\bigcup_k(D_k^n)$). [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §1.3, Exercise 1.3.4 ($D_\infty$ equivalently the set of nilpotent elements). [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
