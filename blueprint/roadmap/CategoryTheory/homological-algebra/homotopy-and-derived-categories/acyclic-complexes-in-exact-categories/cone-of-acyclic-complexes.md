# The cone of a map between exact-category acyclic complexes is acyclic

Let $f:X\to Y$ be a cochain map between acyclic complexes in an exact
category $\mathcal E$. Write $C=\operatorname{Cone}(f)$ with
$C^n=Y^n\oplus X^{n+1}$ and differential

$$d_C^n=\begin{pmatrix} d_Y^n & f^{n+1}\\ 0 & -d_X^{n+1}\end{pmatrix}.$$

Then $C$ is acyclic. The inclusion of $Y$ and projection to $X[1]$
induce a conflation $Z^nY\to Z^nC\to Z^{n+1}X$ in each degree.

## Proof sketch

The maps on cycles $f_Z^n$ are induced by the kernels of the
differentials. The cycle object of the cone is the pullback of
$p_Y^n:Y^n\to Z^{n+1}Y$ along $-f_Z^{n+1}:Z^{n+1}X\to Z^{n+1}Y$.
It maps into $C^n$ by the first projection and $i_X^{n+1}$ on the
second. Admissible pullback gives the stated conflation on cycles.
The map $C^n\to Z^{n+1}C$ has coordinates
$(d_Y^n y+f^{n+1}x,-p_X^{n+1}x)$. It factors as $p_Y^n\oplus 1$
followed by
$(z,x)\mapsto(i_Y^{n+1}z+f^{n+1}x,-p_X^{n+1}x)$.
The second arrow is a pullback of $-p_X^{n+1}$ along
$Z^{n+1}C\to Z^{n+2}X$: the first coordinate minus $f^{n+1}x$
factors uniquely through the kernel $i_Y^{n+1}$. Both arrows are
therefore admissible epis. Their composite has kernel $Z^nC$ by
the same pullback equations, and the resulting conflations factor
$d_C^n$ as required.

## Depends on

- [Quillen exact categories](../../../not-yet-classified/basic/exact-category.md)
- [Cochain complexes](../../../../HomologicalAlgebra/complexes-and-homology/cochain-complex.md)
- [Acyclic complexes in an exact category](acyclic-cochain-complex.md)

## Proof depends on

- [Admissible epimorphisms](../../../not-yet-classified/basic/is-admissible-epi.md)

## Sources

- T. Bühler, *Exact Categories*, Expositiones Mathematicae 28 (2010), 1–69 — [published article](https://doi.org/10.1016/j.exmath.2009.04.004); Lemma 10.3 and Remark 10.4 ([author version](https://arxiv.org/abs/0811.1480)).
