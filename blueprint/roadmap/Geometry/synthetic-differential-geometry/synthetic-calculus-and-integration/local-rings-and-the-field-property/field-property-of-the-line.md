# The field property of the line

Let $\mathcal E$ be a topos and let $R$ be a commutative ring object. $R$ has the **field property**
(in the sense of Kock and Reyes) if, for every natural number $n\geq1$, in the internal logic of
$\mathcal E$

$$
\forall x_1,\dots,x_n\in R:\;\neg\Bigl(\bigwedge_{i=1}^n(x_i=0)\Bigr)\iff\bigvee_{i=1}^n(x_i\text{ invertible}).
$$

For $n=1$ this is $\forall x\,(\neg(x=0)\Rightarrow x\text{ invertible})$, together with
$\forall x\,(x\text{ invertible}\Rightarrow\neg(x=0))$. Unlike the geometric field axiom
$\forall x\,((x\text{ invertible})\vee(x=0))$, this field notion is not a geometric sentence, and
it is compatible with the Kock–Lawvere axiom.

## Depends on

- [Elementary topos](../../../../CategoryTheory/topos-theory/elementary-toposes/is-topos.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §III.10, the field property (10.1) and its discussion; §II.9, (9.7) and (9.10), for the
  geometric and the non-geometric field notions and the remark that the latter is compatible
  with Axiom 1. [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
