# Taylor series on the nilpotent infinitesimals

Let $\mathcal E$ be a topos with countable coproducts, for example a Grothendieck topos, and let $R$
be a commutative $\mathbb Q$-algebra object satisfying the Kock–Lawvere axiom for every $D_k$
(Axiom $1'$). Let $n\geq1$ and let $f:D_\infty^{\,n}\to R$. Then there is a unique formal power
series

$$
\Phi(X_1,\dots,X_n)=\sum_{\alpha\in\mathbb N^n}a_\alpha X^\alpha
$$

with coefficients $a_\alpha$ in $R$ such that $f(d)=\Phi(d)$ for every
$d=(d_1,\dots,d_n)\in D_\infty^{\,n}$; the right-hand side is a finite sum for each $d$, since each
coordinate of $d$ is nilpotent. The coefficient of $X^\alpha$ is
$\frac1{\alpha!}\,\frac{\partial^{|\alpha|}f}{\partial x^\alpha}(0)$. As for all statements about
elements in $\mathcal E$, this holds for elements defined at an arbitrary stage.

## Depends on

- [The object of nilpotent infinitesimals](infinitesimals-of-finite-order.md)
- [The Kock–Lawvere axiom for D_k](../higher-order-infinitesimals-and-taylor-formulae/kock-lawvere-axiom-for-d-k.md)
- [The derivative of a map of the line](../the-kock-lawvere-axiom/derivative.md)

## Proof depends on

- [Taylor's formula in several variables](../higher-order-infinitesimals-and-taylor-formulae/taylor-formula-in-several-variables.md)

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.5, Theorem 5.3 (Taylor's series) and its proof, using Proposition 5.1 and
  Theorem 5.2; §I.5 for the standing assumptions and for the union $D_\infty$. [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
