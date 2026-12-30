# Unravelling of D<: subtyping

**Lemma.** In the subtyping rules of [The calculus D<:](the-calculus-d-sub.md), replace Sel1 and Sel2, whose premise is the typing judgment $\Gamma \vdash x : \{A : S .. U\}$, by

- Sel1': from $\Gamma \vdash \Gamma(x) <: \{A : S .. \top\}$, infer $\Gamma \vdash S <: x.A$;
- Sel2': from $\Gamma \vdash \Gamma(x) <: \{A : \bot .. U\}$, infer $\Gamma \vdash x.A <: U$,

where $\Gamma(x)$ is the type of $x$ in $\Gamma$. The resulting rules no longer refer to typing, and they derive exactly the same subtyping judgments $\Gamma \vdash S <: U$ as the original rules.

## Depends on

- [The calculus D<:](the-calculus-d-sub.md)

## Proof depends on

None.

## Sources

- Jason Z. S. Hu and Ondřej Lhoták, "Undecidability of $D_{<:}$ and its decidable fragments", *Proceedings of the ACM on Programming Languages* 4(POPL), 30 pages, 2020, <https://doi.org/10.1145/3371077>; read in arXiv:1908.05294v1, <https://arxiv.org/abs/1908.05294v1>, whose page labels are used: Section 3, Lemma 2 and its proof, pp. 1:4–1:5.
