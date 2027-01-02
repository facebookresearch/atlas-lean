# Tape-copy rules for the chase computation grid

In the computation-grid signature, fix a constant $a$ as the label of a tape edge. The tape-copy rule pair for $a$ consists of the following tuple-generating dependencies. The left-copy rule is

$$
\forall x,y,y'\,\bigl(T(x,a,y)\land L(y,y')\to\exists x'\,(L(x,x')\land T(x',a,y'))\bigr).
$$

The right-copy rule is

$$
\forall x,x',y\,\bigl(T(x,a,y)\land R(x,x')\to\exists y'\,(T(x',a,y')\land R(y,y'))\bigr).
$$

In each rule the label $a$ is a fixed constant, not a quantified variable.

## Depends on

- [Relational signature for the chase computation grid](chase-grid-signature.md)
- [Tuple- and equality-generating dependencies and the chase](../../dependencies-and-the-chase/tuple-and-equality-generating-dependencies-and-the-chase.md)

## Proof depends on

None.

## Sources

- Michael Meier, Michael Schmidt and Georg Lausen, "On chase termination beyond stratification", Proceedings of the VLDB Endowment 2(1), 970–981 (2009), doi:10.14778/1687627.1687737; arXiv:0906.4228v2, Section 4.1, Theorem 8, proof sketch, items 7–8.
