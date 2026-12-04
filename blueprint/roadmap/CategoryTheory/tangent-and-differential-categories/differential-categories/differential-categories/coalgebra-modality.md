# Coalgebra modalities

An **additive symmetric monoidal category** is a symmetric monoidal category
$(\mathcal X,\otimes,\top)$ whose hom-sets are commutative monoids, with composition additive in
each variable, $h\circ(f+g)=h\circ f+h\circ g$, $(f+g)\circ k=f\circ k+g\circ k$,
$h\circ0=0$ and $0\circ k=0$, and whose tensor product is additive,
$(f+g)\otimes h=f\otimes h+g\otimes h$ and $0\otimes h=0$. Biproducts are not required.

A **coalgebra modality** on such a category is a [comonad](comonad.md) $(!,\delta,\varepsilon)$,
with comultiplication $\delta:\,!\Rightarrow\,!!$ and counit $\varepsilon:\,!\Rightarrow1$,
together with natural transformations

$$
\Delta_X:\,!X\longrightarrow\,!X\otimes\,!X,\qquad e_X:\,!X\longrightarrow\top
$$

such that each $(!X,\Delta_X,e_X)$ is a comonoid, coassociative and counital, and each
$\delta_X:\,!X\to\,!!X$ is a morphism of comonoids:
$e_{!X}\circ\delta_X=e_X$ and $\Delta_{!X}\circ\delta_X=(\delta_X\otimes\delta_X)\circ\Delta_X$.

The comonoids need not be cocommutative, and $!$ need not be a monoidal functor. A map
$!A\to B$, a morphism of the coKleisli category of $!$, is regarded as a smooth map from $A$ to
$B$, while the morphisms of $\mathcal X$ are the linear maps. Storage modalities, the exponential
modalities of models of linear logic, are special examples of coalgebra modalities.

## Depends on

- [Comonads](comonad.md)
- [Natural transformation](../../../categories-and-functors/natural-transformation.md)

## Proof depends on

## Sources

- R. F. Blute, J. R. B. Cockett and R. A. G. Seely, *Differential categories*, Mathematical
  Structures in Computer Science 16 (2006), no. 6, 1049–1083, doi:10.1017/S0960129506005676: the
  opening of §2 (additive symmetric monoidal categories), Definition 2.1 (coalgebra modalities)
  with the remarks following it, and Example 2.2(2).
  [Authors' copy](https://www.math.mcgill.ca/rags/difftl/difftl.pdf).
- R. F. Blute, J. R. B. Cockett and R. A. G. Seely, *Cartesian differential categories*, Theory and
  Applications of Categories 22 (2009), no. 23, 622–672, §3.1, where the definition is recalled.
  [TAC](http://www.tac.mta.ca/tac/volumes/22/23/22-23abs.html).
