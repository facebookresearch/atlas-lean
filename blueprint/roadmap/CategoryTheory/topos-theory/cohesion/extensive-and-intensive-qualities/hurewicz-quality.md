# The Hurewicz quality

Let $p_!\dashv p^*\dashv p_*\dashv p^!$ make $\mathcal E$ a category of cohesion relative
to the cartesian closed extensive category $\mathcal S$.

The **Hurewicz category** $\mathcal H$ has the objects of $\mathcal E$ and morphism objects

$$
\mathcal H(X,Y)=p_!(Y^X)\quad\text{in }\mathcal S.
$$

Its identity comes from $1_{\mathcal E}\to X^X$ after applying $p_!$, and its composition is

$$
p_!(Z^Y)\times p_!(Y^X)
\xrightarrow{\cong}p_!(Z^Y\times Y^X)
\xrightarrow{p_!(\mathrm{comp})}p_!(Z^X).
$$

The first map is the inverse product comparison. Its underlying ordinary hom-set is
$\operatorname{Hom}_{\mathcal S}(1,p_!(Y^X))$; a morphism object is not an external set when
$\mathcal S$ is an arbitrary base.

There is a canonical functor $h:\mathcal E\to\mathcal H$, identity on objects, which sends
$f:X\to Y$ to $1\cong p_!1\xrightarrow{p_!\widehat f}p_!(Y^X)$.
The category $\mathcal H$ is cartesian closed and extensive. With $q^*=hp^*$ and
$q_!X=q_*X=p_!X$, it is a quality type over $\mathcal S$, and $h$ is an extensive quality.
Moreover $h$ preserves finite products and exponentiation.

On a morphism $a:1\to p_!(Y^X)$, the common functor $q_!=q_*$ acts by
$p_!X\xrightarrow{a\times1}p_!(Y^X)\times p_!X\cong p_!(Y^X\times X)
\xrightarrow{p_!\mathrm{ev}}p_!Y$.
All the cohesion axioms, including Continuity, are retained. No equalizer or topos
hypothesis is imposed on the two categories.

## Depends on

- [Extensive qualities](extensive-quality.md)
- [Category of cohesion](../categories-of-cohesion/category-of-cohesion.md)
- [Quality type](../categories-of-cohesion/quality-type.md)
- [Monoidal closed category](../../../monoidal-categories/monoidal-closed-category.md)

## Proof depends on

- [Continuity and its epic and monic variants](../pre-cohesion-and-continuity/continuity-axiom.md)
- [Frobenius reciprocity and exponential-ideal criteria](../../../adjunctions-and-kan-extensions/points-to-pieces-transformations/frobenius-and-exponential-ideal-criteria.md)

## Sources

- F. W. Lawvere, *Axiomatic cohesion*, Theory and Applications of Categories 19 (2007),
  41–49, Theorem 1 (Hurewicz) and its proof, following Definition 3.
  [Paper](https://tac.mta.ca/tac/volumes/19/3/19-03.pdf).
