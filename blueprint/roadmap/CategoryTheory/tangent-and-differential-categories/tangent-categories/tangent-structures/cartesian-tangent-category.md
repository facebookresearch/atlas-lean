# Cartesian tangent categories

Let $(\mathcal X,\mathbb T)$ be a [tangent category](tangent-structure.md) with
$\mathbb T=(T,p,0,+,\ell,c)$. The product category $\mathcal X\times\mathcal X$ carries the
componentwise tangent structure $\mathbb T\times\mathbb T$, with tangent functor $T\times T$ and
the transformations $p\times p$, $0\times0$, $+\times+$, $\ell\times\ell$ and $c\times c$.

$(\mathcal X,\mathbb T)$ is a **cartesian tangent category** if

1. $\mathcal X$ has finite products and $T$ preserves them: for all objects $X,Y$ the canonical
   morphism $s=\langle T(\pi_0),T(\pi_1)\rangle:T(X\times Y)\to TX\times TY$ is invertible, and
   $T$ sends a terminal object to a terminal object; and
2. the product functor $\times:\mathcal X\times\mathcal X\to\mathcal X$, together with the natural
   isomorphism $\alpha=s^{-1}:TX\times TY\to T(X\times Y)$, is a strong morphism of tangent
   categories from $(\mathcal X\times\mathcal X,\mathbb T\times\mathbb T)$ to
   $(\mathcal X,\mathbb T)$.

Condition 2 asks that $\alpha$ be compatible with $p$, $0$, $+$, $\ell$ and $c$ in the sense of
morphisms of tangent categories, and that the product functor preserve the pullbacks and equalizers
of the componentwise tangent structure. A morphism of cartesian tangent categories is a morphism of
tangent categories whose functor preserves finite products.

In a cartesian tangent category a morphism $f:A\times B\to C$ has partial tangents
$T_A(f)=T(f)\circ s^{-1}\circ(1\times0_B):TA\times B\to TC$ and
$T_B(f)=T(f)\circ s^{-1}\circ(0_A\times1):A\times TB\to TC$, and

$$
T(f)=+_C\circ\bigl\langle T_A(f)\circ(1\times p_B)\circ s,\;T_B(f)\circ(p_A\times1)\circ s\bigr\rangle .
$$

## Depends on

- [Tangent structures and tangent categories](tangent-structure.md)
- [Terminal object](../../../limits-and-colimits/shapes-of-limits/terminal-object.md)
- [Limit of a diagram](../../../limits-and-colimits/limits-of-diagrams/limit-of-diagram.md)

## Proof depends on

## Sources

- J. R. B. Cockett and G. S. H. Cruttwell, *Differential structure, tangent structure, and SDG*,
  Applied Categorical Structures 22 (2014), no. 2, 331–417, doi:10.1007/s10485-013-9312-0:
  §2.4, Definition 2.8 (cartesian tangent categories and their morphisms), Definition 2.9 and
  Proposition 2.10 (partial tangents), with Definition 2.7 for strong morphisms.
  [Authors' copy](https://www.reluctantm.com/gcruttw/publications/sman3.pdf).
