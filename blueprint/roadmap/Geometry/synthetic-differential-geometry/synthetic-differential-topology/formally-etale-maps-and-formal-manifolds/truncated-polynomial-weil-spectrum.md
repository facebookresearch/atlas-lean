# The Weil spectrum of a total-degree truncated polynomial algebra

Let $k$ be an external commutative ring, let $\mathcal E$ have finite limits,
and let $R$ be a commutative $k$-algebra object. Fix $r,n\geq0$ and let
$B=\{\alpha\in\mathbb N^n\mid |\alpha|\leq r\}$. Use the finite-coordinate
Weil algebra $W_{r,n}=k^B$ with $1=e_0$, augmentation the $0$-coordinate,
and multiplication

$$
e_\alpha e_\beta=
\begin{cases}
e_{\alpha+\beta}&|\alpha+\beta|\leq r,\\
0&|\alpha+\beta|>r.
\end{cases}
$$

Then evaluation on the degree-one generators gives a canonical isomorphism

$$
\operatorname{Spec}_R(W_{r,n})\cong D_r(n),
$$

carrying the augmentation point to the zero vector. The identification
represents the same unital algebra homomorphisms at every parameter object.
If $n=0$ or $r=0$, the algebra is $k$ and its spectrum is the zero singleton;
use $D_r(0)=1$. No KL or characteristic hypothesis is required.

## Proof sketch

The algebra has presentation
$k[X_1,\ldots,X_n]/(X^\alpha\mid |\alpha|=r+1)$: discard the coefficients
of higher degree to obtain its unique finite monomial normal form.
Associativity and the other algebra laws follow from truncated monomial
multiplication. The augmentation ideal has zero $(r+1)$st power. Its rank
$N$ is at least $r+1$ if $n\geq1$, so $I^N=0$; for $n=0$ the ideal is zero.
The presentation's equations at an $R$-valued point are exactly the defining
mixed-product equations of $D_r(n)$.

## Depends on

- [The infinitesimal object Spec_R(W) of a Weil algebra](../../kock-lawvere-axiom/spectra-of-weil-algebras/spectrum-of-a-weil-algebra.md)
- [Coordinate neighbour relations and the empty-coordinate convention](coordinate-neighbour-relation.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.6, the mixed-product definition of
  $D_r(n)$; §I.12, (12.1), spectra by polynomial presentations; §I.16, the
  specified-basis definition of Weil algebras and Exercise 16.1, which asks for
  the Weil algebra of $D_r(n)$. The displayed finite algebra and its monomial
  normal form supply that construction over any $k$.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
