# Cartesian differential categories

Let $\mathcal X$ be a [cartesian left additive category](cartesian-left-additive-category.md).
A **cartesian differential operator** on $\mathcal X$ assigns to every morphism $f:X\to Y$ a
morphism $D[f]:X\times X\to Y$ such that the following hold for all morphisms $f$ and $g$ for
which the composites are defined and all $a,b,c:Z\to X$; in $D[f]\circ\langle a,c\rangle$ the
first argument $a$ is the direction and the second $c$ the point.

1. $D[f+g]=D[f]+D[g]$ and $D[0]=0$.
2. $D[f]\circ\langle a+b,c\rangle=D[f]\circ\langle a,c\rangle+D[f]\circ\langle b,c\rangle$ and
   $D[f]\circ\langle0,c\rangle=0$.
3. $D[1_X]=\pi_0$, $D[\pi_0]=\pi_0\circ\pi_0$ and $D[\pi_1]=\pi_1\circ\pi_0$.
4. $D[\langle f,g\rangle]=\langle D[f],D[g]\rangle$.
5. (Chain rule) $D[g\circ f]=D[g]\circ\langle D[f],\,f\circ\pi_1\rangle$.
6. $D[D[f]]\circ\langle\langle a,0\rangle,\langle b,c\rangle\rangle=D[f]\circ\langle a,c\rangle$.
7. (Symmetry of mixed partial derivatives)
   $D[D[f]]\circ\langle\langle0,a\rangle,\langle b,c\rangle\rangle
   =D[D[f]]\circ\langle\langle0,b\rangle,\langle a,c\rangle\rangle$.

A **cartesian differential category** is a cartesian left additive category with a cartesian
differential operator. Axiom 1 says that differentiation is additive, 2 that $D[f]$ is additive in
its first argument, 3 and 4 that it is compatible with the product structure, and 6 expresses that
$D[f]$ is linear in its first argument. A morphism $f$ is **linear** if $D[f]=f\circ\pi_0$;
linear morphisms are additive, contain the identities, projections and zero morphisms, and are
closed under composition, sums and pairing.

## Depends on

- [Cartesian left additive categories](cartesian-left-additive-category.md)

## Proof depends on

## Sources

- R. F. Blute, J. R. B. Cockett and R. A. G. Seely, *Cartesian differential categories*, Theory and
  Applications of Categories 22 (2009), no. 23, 622–672: Definition 2.1.1 (axioms [CD.1]–[CD.7]),
  Remark 2.1.3, Definition 2.1.4, Definition 2.2.1 and Lemma 2.2.2 (linear maps).
  [TAC](http://www.tac.mta.ca/tac/volumes/22/23/22-23abs.html).
- J. R. B. Cockett and G. S. H. Cruttwell, *Differential structure, tangent structure, and SDG*,
  Applied Categorical Structures 22 (2014), no. 2, 331–417, doi:10.1007/s10485-013-9312-0,
  Definition 4.1 and Proposition 4.2 (an equivalent form of [CD.6]–[CD.7]).
  [Authors' copy](https://www.reluctantm.com/gcruttw/publications/sman3.pdf).
