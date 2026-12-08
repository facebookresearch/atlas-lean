# The line is infinitesimally linear

Let $\mathcal E$ be a cartesian closed category with finite limits, and let $R$ be a
commutative ring object satisfying Kock's Axiom $1''$: for every $k,n\geq1$, every
map $D_k(n)\to R$ is represented uniquely by a polynomial of total degree at most
$k$, with coefficients in $R$.

Then $R$ is infinitesimally linear. More explicitly, if
$t_i:D\to R$ have common base point $a$, write
$t_i(d)=a+d b_i$ using Axiom $1$. Their unique common extension is

$$
\ell(d_1,\ldots,d_n)=a+\sum_{i=1}^n d_i b_i
\qquad ((d_1,\ldots,d_n)\in D(n)).
$$

These assertions hold with arbitrary parameters. In particular, if $R$ is a
commutative $k$-algebra object satisfying the general Kock–Lawvere axiom
$1_k^W$, then $R$ is infinitesimally linear, since that axiom implies Axiom $1''$.
Here $k$ is a commutative ring; no field hypothesis is needed for this consequence.

## Depends on

- [Infinitesimally linear object](infinitesimally-linear-object.md)
- [The Kock–Lawvere axiom for D_k(n)](../../kock-lawvere-axiom/higher-order-infinitesimals-and-taylor-formulae/kock-lawvere-axiom-for-d-k-n.md)
- [The general Kock–Lawvere axiom](../../kock-lawvere-axiom/spectra-of-weil-algebras/general-kock-lawvere-axiom.md)
- [The Kock–Lawvere axiom](../../kock-lawvere-axiom/the-kock-lawvere-axiom/kock-lawvere-axiom.md)

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Mathematical Society
  Lecture Note Series 333, Cambridge University Press, 2006, Proposition I.6.4,
  Axiom $1_k^W$ in I.16, and Proposition I.16.2.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
