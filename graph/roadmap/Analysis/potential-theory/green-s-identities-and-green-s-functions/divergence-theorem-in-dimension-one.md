# Divergence theorem in dimension one

**Theorem (Hunter, §1.12, Theorem 1.46, p. 17, with $n=1$).** Let $U\subset\mathbb R$ be a bounded open set with $C^1$ boundary, and let $X\in C^1(\overline U)$ be real-valued. At a boundary point $p$, the outward unit normal $\nu(p)$ is $+1$ if $U$ lies locally to the left of $p$ and $-1$ if it lies locally to the right. Then

$$
\int_U X'(x)\,dx=\sum_{p\in\partial U}X(p)\,\nu(p).
$$

In dimension one the divergence is $X'$, and Hunter’s boundary graph formulas (§1.10.3, p. 16) give unit surface measure at each boundary point. Thus the boundary integral in Theorem 1.46 is the signed sum above.

## Depends on

- [Domain with $C^k$ boundary](../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-boundary-of-class.md)
- [Continuous derivatives up to the boundary](differentiability-up-to-the-boundary.md)

## Sources

- John K. Hunter, [*Notes on Partial Differential Equations*](https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf), UC Davis, June 18, 2014, §1.10.3, p. 16 (outward normal and surface measure in boundary graph coordinates); §1.12, Theorem 1.46, p. 17 (divergence theorem).
