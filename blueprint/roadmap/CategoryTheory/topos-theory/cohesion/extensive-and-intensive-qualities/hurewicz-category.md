# Hurewicz category and its canonical functors

Let $p_!\dashv p^*\dashv p_*\dashv p^!$ make $\mathcal E$ a category of cohesion over
$\mathcal S$. The **Hurewicz category** $\mathcal H$ has the objects of $\mathcal E$ and
$\mathcal S$-valued hom objects

$$
\mathcal H(X,Y)=p_!(Y^X).
$$

Its identity is obtained from $1\to X^X$ by $p_!$ and $1\cong p_!1$; its composition
is $p_!(Z^Y)\times p_!(Y^X)\cong p_!(Z^Y\times Y^X)\to p_!(Z^X)$, using the inverse
canonical product comparison and composition of exponentials. The ordinary hom-set is
$\operatorname{Hom}_{\mathcal S}(1,p_!(Y^X))$, not the hom object itself.

The canonical $h:\mathcal E\to\mathcal H$ is identity on objects and sends
$f:X\to Y$ to $1\cong p_!1\xrightarrow{p_!\widehat f}p_!(Y^X)$.
Put $q^*=hp^*$ and let the common functor $q$ send $X$ to $p_!X$. On an arrow
$a:1\to p_!(Y^X)$, it is the composite

$$
p_!X\xrightarrow{a\times1}p_!(Y^X)\times p_!X
\cong p_!(Y^X\times X)\xrightarrow{p_!\mathrm{ev}}p_!Y.
$$

## Depends on

- [Category of cohesion](../categories-of-cohesion/category-of-cohesion.md)
- [Monoidal closed category](../../../monoidal-categories/monoidal-closed-category.md)

## Proof depends on

## Sources

- F. W. Lawvere, *Axiomatic cohesion*, TAC 19 (2007), 41–49,
  the construction in Theorem 1 (Hurewicz), following Definition 3.
  [Paper](https://tac.mta.ca/tac/volumes/19/3/19-03.pdf).
