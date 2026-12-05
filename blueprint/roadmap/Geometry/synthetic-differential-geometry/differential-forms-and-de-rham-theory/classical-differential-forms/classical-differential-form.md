# Classical differential forms

Let $\mathcal E$ be a cartesian closed category with finite limits, $R$ a commutative ring object and
$D\subseteq R$ its first-order infinitesimals.
Let $M$ be an object and $V$ an object on which the multiplicative monoid $(R,\cdot)$ acts. A
**differential $n$-form** on $M$ with values in $V$, in the classical sense, is a law $\omega$ which to
every $n$-tuple $(t_1,\dots,t_n)$ of tangent vectors $t_i:D\to M$ with a common base point associates
$\omega(t_1,\dots,t_n)\in V$, such that

- $\omega(t_1,\dots,\lambda\cdot t_i,\dots,t_n)=\lambda\cdot\omega(t_1,\dots,t_i,\dots,t_n)$ for every
  $\lambda\in R$ and $i=1,\dots,n$, where $(\lambda\cdot t)(d)=t(\lambda d)$; and
- $\omega(t_{\sigma(1)},\dots,t_{\sigma(n)})=\mathrm{sign}(\sigma)\,\omega(t_1,\dots,t_n)$ for every
  permutation $\sigma$ of $\{1,\dots,n\}$.

## Depends on

- [Tangent bundle M^D](../../microlinearity-and-tangent-bundles/tangent-bundles/tangent-bundle.md)
- [The object D of first-order infinitesimals](../../kock-lawvere-axiom/the-kock-lawvere-axiom/first-order-infinitesimals.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.14, Definition 14.1, (14.1)–(14.2). [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
