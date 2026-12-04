# Differential categories

Let $\mathcal X$ be an additive symmetric monoidal category with a
[coalgebra modality](coalgebra-modality.md) $(!,\delta,\varepsilon,\Delta,e)$, with tensor unit
$\top$ and symmetry $\sigma$; associativity and unit isomorphisms are suppressed. A
**differential combinator** assigns to every morphism $f:\,!A\to B$ a morphism
$D[f]:A\otimes\,!A\to B$, its derivative, such that $D[0]=0$, $D[f+g]=D[f]+D[g]$, the assignment
is natural in $A$ and $B$ (if $v\circ f=g\circ\,!u$ then $v\circ D[f]=D[g]\circ(u\otimes\,!u)$),
and

1. (Constant maps) $D[e_A]=0$;
2. (Product rule) for $f:\,!A\to B$ and $g:\,!A\to C$,
   $D[(f\otimes g)\circ\Delta_A]=(D[f]\otimes g)\circ(1_A\otimes\Delta_A)
   +(f\otimes D[g])\circ(\sigma_{A,!A}\otimes1)\circ(1_A\otimes\Delta_A)$;
3. (Linear maps) $D[f\circ\varepsilon_A]=f\circ(1_A\otimes e_A)$ for $f:A\to B$;
4. (Chain rule) for $f:\,!A\to B$ and $g:\,!B\to C$,
   $D[g\circ\,!f\circ\delta_A]=D[g]\circ\bigl(D[f]\otimes(!f\circ\delta_A)\bigr)\circ(1_A\otimes\Delta_A)$.

A **differential category** is an additive symmetric monoidal category with a coalgebra modality
and a differential combinator.

Equivalently, the structure is given by a **deriving transformation**, a natural transformation
$d_A:A\otimes\,!A\to\,!A$ with

1. $e_A\circ d_A=0$;
2. $\Delta_A\circ d_A=(d_A\otimes1)\circ(1_A\otimes\Delta_A)+(1\otimes d_A)\circ(\sigma_{A,!A}\otimes1)\circ(1_A\otimes\Delta_A)$;
3. $\varepsilon_A\circ d_A=1_A\otimes e_A$;
4. $\delta_A\circ d_A=d_{!A}\circ(d_A\otimes\delta_A)\circ(1_A\otimes\Delta_A)$;

the two descriptions correspond by $D[f]=f\circ d_A$ and $d_A=D[1_{!A}]$.

## Depends on

- [Coalgebra modalities](coalgebra-modality.md)

## Proof depends on

## Sources

- R. F. Blute, J. R. B. Cockett and R. A. G. Seely, *Differential categories*, Mathematical
  Structures in Computer Science 16 (2006), no. 6, 1049–1083, doi:10.1017/S0960129506005676:
  Definition 2.3 with axioms [D.1]–[D.4] (differential combinators), Definition 2.4 (differential
  categories), Definition 2.5 with [d.1]–[d.4] (deriving transformations) and Proposition 2.6
  (the equivalence).
  [Authors' copy](https://www.math.mcgill.ca/rags/difftl/difftl.pdf).
- R. F. Blute, J. R. B. Cockett and R. A. G. Seely, *Cartesian differential categories*, Theory and
  Applications of Categories 22 (2009), no. 23, 622–672, §3.1, where the definition is recalled
  with $d_\otimes=D_\otimes[1]$.
  [TAC](http://www.tac.mta.ca/tac/volumes/22/23/22-23abs.html).
