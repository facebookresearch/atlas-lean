# Acyclic complexes in an exact category

Let $\mathcal E$ be an exact category. An integer-graded cochain
complex $X$ in $\mathcal E$ is **acyclic for its exact structure** if
there are conflations

$$Z^nX\xrightarrow{i_X^n}X^n\xrightarrow{p_X^n}Z^{n+1}X$$

for every $n\in\mathbb Z$, with $d_X^n=i_X^{n+1}p_X^n$. A conflation
here is a kernel–cokernel pair in the selected exact structure.
In particular each $i_X^n$ is a kernel of $d_X^n$: the following
$i_X^{n+1}$ is monic and $i_X^n$ is a kernel of $p_X^n$.

## Depends on

- [Quillen exact categories](../../../not-yet-classified/basic/exact-category.md)
- [Cochain complexes](../../../../HomologicalAlgebra/complexes-and-homology/cochain-complex.md)

## Sources

- T. Bühler, *Exact Categories*, Expositiones Mathematicae 28 (2010), 1–69 — [published article](https://doi.org/10.1016/j.exmath.2009.04.004); Definition 10.1 and Remark 10.2 ([author version](https://arxiv.org/abs/0811.1480)).
