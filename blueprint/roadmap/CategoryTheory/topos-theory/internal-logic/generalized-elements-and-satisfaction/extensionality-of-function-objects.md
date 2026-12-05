# Extensionality for exponential objects

Let $\mathcal E$ be a cartesian closed category, let $R$ and $D$ be objects, and let
$\mathrm{ev}:R^D\times D\to R$ be the evaluation arrow. For elements $f_1,f_2:X\to R^D$ defined at a
stage $X$, a later stage $\alpha:Y\to X$ and an element $d:Y\to D$, write
$f_i(d)=\mathrm{ev}\circ\langle f_i\circ\alpha,d\rangle:Y\to R$. If $f_1(d)=f_2(d)$ for every arrow
$\alpha:Y\to X$ and every element $d:Y\to D$ (in Kock's notation, $\vdash_X\forall d\in D:\,f_1(d)=f_2(d)$),
then $f_1=f_2$. The converse holds trivially.

## Depends on

- [Monoidal closed category](../../../monoidal-categories/monoidal-closed-category.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §II.4, Proposition 4.1 (extensionality principle for elements of
  function objects), with (4.1)–(4.5), and §II.2 for the satisfaction relation $\vdash_X$.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
