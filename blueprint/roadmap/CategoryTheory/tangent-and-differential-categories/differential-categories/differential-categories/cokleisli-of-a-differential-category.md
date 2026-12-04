# The coKleisli category of a differential category is cartesian differential

Let $\mathcal X$ be a [differential category](differential-category.md) with coalgebra modality
$(S,\delta,\varepsilon,\Delta,e)$, differential combinator $D_\otimes$ and deriving transformation
$d=D_\otimes[1]$, and suppose that $\mathcal X$ has finite biproducts $X\times Y$. Its coKleisli
category $\mathcal X_S$ has the objects of $\mathcal X$, morphisms $X\to Y$ the morphisms
$SX\to Y$ of $\mathcal X$, identities $\varepsilon_X$, and composite of $f:SX\to Y$ and
$g:SY\to Z$ equal to $g\circ S(f)\circ\delta_X$. It is a
[cartesian left additive category](../cartesian-differential-categories/cartesian-left-additive-category.md):
the sum of coKleisli morphisms is their sum in $\mathcal X$, and the product of $X$ and $Y$ is
$X\times Y$ with projections $\pi_0\circ\varepsilon_{X\times Y}$ and
$\pi_1\circ\varepsilon_{X\times Y}$. For a coKleisli morphism $f:SX\to Y$ put

$$
D_\times[f]=D_\otimes[f]\circ(\varepsilon_X\otimes1_{SX})\circ\bigl(S(\pi_0)\otimes S(\pi_1)\bigr)\circ\Delta_{X\times X}:
S(X\times X)\longrightarrow Y .
$$

**Theorem.** $D_\times$ satisfies axioms 1–6 of a
[cartesian differential operator](../cartesian-differential-categories/cartesian-differential-category.md)
on $\mathcal X_S$. If moreover the deriving transformation satisfies

$$
d_X\circ(1_X\otimes d_X)=d_X\circ(1_X\otimes d_X)\circ(\sigma_{X,X}\otimes1_{SX}):
X\otimes X\otimes SX\longrightarrow SX ,
$$

then axiom 7 holds as well, and $\mathcal X_S$ is a cartesian differential category. In
particular the coKleisli category of a differential storage category with biproducts, in which the
deriving transformation is obtained from the bialgebra structure of the storage modality, is a
cartesian differential category.

## Depends on

- [Differential categories](differential-category.md)
- [Cartesian left additive categories](../cartesian-differential-categories/cartesian-left-additive-category.md)
- [Cartesian differential categories](../cartesian-differential-categories/cartesian-differential-category.md)

## Proof depends on

## Sources

- R. F. Blute, J. R. B. Cockett and R. A. G. Seely, *Cartesian differential categories*, Theory and
  Applications of Categories 22 (2009), no. 23, 622–672: Proposition 1.3.3 (coKleisli
  categories of comonads on left additive categories), §3.2 (the operator $D_\times$),
  Lemma 3.2.2 (axioms [CD.1]–[CD.6]), Lemma 3.2.3 (axiom [CD.7] under the displayed equation)
  and Proposition 3.2.1 (differential storage categories), with §3.1 for differential storage
  categories.
  [TAC](http://www.tac.mta.ca/tac/volumes/22/23/22-23abs.html).
- R. F. Blute, J. R. B. Cockett and R. A. G. Seely, *Differential categories*, Mathematical
  Structures in Computer Science 16 (2006), no. 6, 1049–1083, doi:10.1017/S0960129506005676,
  Definition 4.10 (differential storage categories).
  [Authors' copy](https://www.math.mcgill.ca/rags/difftl/difftl.pdf).
