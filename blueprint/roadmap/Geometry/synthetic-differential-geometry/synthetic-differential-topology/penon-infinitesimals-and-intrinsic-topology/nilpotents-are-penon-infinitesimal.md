# Nilpotent infinitesimals are Penon infinitesimals

Let $\mathcal E$ be an elementary topos, and let $R$ be a commutative ring object
satisfying Penon's field-of-fractions condition, the case $n=1$ of the field
property:

$$
\neg(0=1),\qquad
\forall a\in R:\ \neg(a=0)\Longrightarrow a\text{ is invertible}.
$$

Then for every $r\geq0$,

$$
D_r=\{d\in R\mid d^{r+1}=0\}\ \subseteq\ \Delta_R(0)=\{d\mid\neg\neg(d=0)\},
$$

so the object $D_\infty$ of nilpotent elements, the union of the $D_r$, is
contained in $\Delta_R(0)$ whenever this union exists in $\mathcal E$. More
generally, if $d\in R^n$ and $d_i^{r_i+1}=0$ for each coordinate, then
$\neg\neg(d=0)$; in particular $D_r(n)\subseteq\Delta(n)$ for every $r$. The inclusions hold with arbitrary parameters.

## Proof sketch

If $d^{r+1}=0$ and $de=1$, then $1=(de)^{r+1}=0$; so such a $d$ is not invertible.
The field-of-fractions condition therefore rules out $\neg(d=0)$ and gives
$\neg\neg(d=0)$. Apply the finite-product theorem for Penon neighbourhoods
to these coordinate conclusions. Every coordinate of an element of $D_r(n)$
satisfies $d_i^{r+1}=0$.

## Depends on

- [Penon infinitesimals](penon-infinitesimals.md)
- [The field property of the line](../../synthetic-calculus-and-integration/local-rings-and-the-field-property/field-property-of-the-line.md)
- [The object of nilpotent infinitesimals](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/infinitesimals-of-finite-order.md)
- [The objects D_k, D(n) and D_k(n)](../../kock-lawvere-axiom/higher-order-infinitesimals-and-taylor-formulae/higher-order-infinitesimals.md)

## Proof depends on

- [Penon neighbourhoods commute with finite products](penon-neighbourhoods-of-finite-products.md)

## Sources

- J. Penon, *Infinitésimaux et intuitionnisme*, Cahiers de topologie et géométrie
  différentielle catégoriques 22 (1981), no. 1, pp. 67–72: p. 68, the
  infinitesimal formula; p. 71, condition 3 of the final proposition, explicitly
  $\neg(a=0)\Rightarrow a$ invertible and $\neg(0=1)$.
  [Published article](https://www.numdam.org/item/CTGDC_1981__22_1_67_0/).
- I. Moerdijk and G. E. Reyes, *Models for Smooth Infinitesimal Analysis*,
  Springer, 1991, Chapter VII, §2, Proposition 2.15.1(i), first-order
  infinitesimals are not invertible, and Remark 2.15.2, the field axiom
  $\forall x\,(x\neq0\rightarrow x\text{ invertible})$ for comparing the
  non-invertible elements with $\{x\mid\neg\neg(x=0)\}$.
  [doi:10.1007/978-1-4757-4143-8](https://doi.org/10.1007/978-1-4757-4143-8).
- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §III.10, Theorem 10.1 and Corollary 10.2,
  which give the field property in the models of that section, and the proof of
  Theorem 10.3, (10.6), which derives from the field property that
  $\neg\neg\{0\}\subseteq R^n$ consists of the tuples with no invertible coordinate; §I.5 and §I.6 for $D_\infty$ and $D_r(n)$. The proof above isolates the field-property argument, without
  asserting it for every local ring.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
