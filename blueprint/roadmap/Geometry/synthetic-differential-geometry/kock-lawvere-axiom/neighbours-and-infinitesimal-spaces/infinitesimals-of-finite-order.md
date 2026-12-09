# The object of nilpotent infinitesimals

Let $\mathcal E$ be a topos with countable coproducts, for example a Grothendieck topos, and let $R$
be a commutative ring object. For $k\geq1$ let $D_k=\{x\in R\mid x^{k+1}=0\}$. The object of
**nilpotent infinitesimals** is the union of subobjects

$$
D_\infty=\bigcup_{k\geq1}D_k\subseteq R,
$$

the image of the induced map $\coprod_{k\geq1}D_k\to R$; it is the extension of the infinitary
disjunction $\bigvee_{k\geq1}(x^{k+1}=0)$, "$x$ is nilpotent". Its $n$-fold power is
$D_\infty^{\,n}\subseteq R^n$; since unions of subobjects are stable under pullback in a topos,
$D_\infty^{\,n}=\bigcup_k(D_k)^n$. The countable coproducts supply this union.

## Depends on

- [The objects D_k, D(n) and D_k(n)](../higher-order-infinitesimals-and-taylor-formulae/higher-order-infinitesimals.md)
- [Elementary topos](../../../../CategoryTheory/topos-theory/elementary-toposes/is-topos.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.5, the definition of $D_\infty$ after Theorem 5.2, with the requirement
  stated there that $\mathcal E$ have unions of subobjects with good exactness properties, and the
  proof of Theorem 5.3 ($D_\infty^n=\bigcup_k(D_k^n)$); §II.9 for "$x$ is nilpotent" as an infinitary
  geometric formula. [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §1.3, Exercise 1.3.4 ($D_\infty$ equivalently the set of nilpotent
  elements). [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
