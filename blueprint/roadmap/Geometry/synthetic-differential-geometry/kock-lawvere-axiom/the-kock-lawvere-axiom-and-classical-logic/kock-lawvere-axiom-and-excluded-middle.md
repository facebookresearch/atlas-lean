# The Kock–Lawvere axiom is incompatible with excluded middle

Let $\mathcal E$ be a topos and let $R$ be a commutative ring object of $\mathcal E$ satisfying the
Kock–Lawvere axiom. If the internal logic of $\mathcal E$ satisfies the law of excluded middle, that
is, if $\mathcal E$ is Boolean, then $0=1$ in $R$, so $R$ is a terminal object.

The argument, due to Schanuel: by excluded middle, $g(d)=1$ for $d\neq0$ and $g(d)=0$ for $d=0$
defines a map $g:D\to R$. If $D=\{0\}$, then $0=1$ by the preceding result. Otherwise, by excluded
middle there is $d_0\in D$ with $d_0\neq0$; by the Kock–Lawvere axiom $g(d)=g(0)+d\cdot b$ for all
$d\in D$, and substituting $d_0$ gives $1=d_0\,b$, which squared yields $1=0$.

## Depends on

- [The Kock–Lawvere axiom](../the-kock-lawvere-axiom/kock-lawvere-axiom.md)
- [Elementary topos](../../../../CategoryTheory/topos-theory/elementary-toposes/is-topos.md)

## Proof depends on

- [The Kock–Lawvere axiom forces D to differ from {0} unless 0 = 1](d-is-not-zero.md)

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.1, Exercise 1.1 (Schanuel), with its argument and conclusion ("Axiom 1 is
  incompatible with the law of excluded middle"). [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
