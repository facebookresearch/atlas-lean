# Smooth points of a pole hypersurface are manifold points

Let $H\in\mathbb C[z_1,\ldots,z_d]$ be nonconstant, $d\ge1$, with square-free part $H^s$ and zero set $V\subseteq\mathbb C^d$, and let $w\in V$ be a [smooth point](smooth-points-of-a-pole-hypersurface.md) with $\partial H^s/\partial z_j(w)\ne0$. Write $\hat z\in\mathbb C^{d-1}$ for $z$ with its $j$-th coordinate removed. Then there are open neighbourhoods $A$ of $\hat w$ in $\mathbb C^{d-1}$ and $B$ of $w_j$ in $\mathbb C$ and a holomorphic function $g:A\to B$ with $g(\hat w)=w_j$ such that, for $\hat z\in A$ and $z_j\in B$,

$$H(z)=0\iff z_j=g(\hat z).$$

In particular $V$ is a complex submanifold of $\mathbb C^d$ of dimension $d-1$ near $w$.

## Depends on

- [Smooth points of a pole hypersurface](smooth-points-of-a-pole-hypersurface.md)

## Proof depends on

- [Implicit function theorem for holomorphic functions](../../../../../../Analysis/complex-analysis/several-complex-variables/zero-sets-of-holomorphic-functions/implicit-function-theorem-for-holomorphic-functions.md)

## Sources

- S. Melczer, *An Invitation to Analytic Combinatorics: From One to Several Variables*, Texts and Monographs in Symbolic Computation, Springer (2021), <https://doi.org/10.1007/978-3-030-67080-1>; read in the author's submitted manuscript (September 2020) <https://melczer.ca/files/Melczer-SubmittedManuscript.pdf>, numbering of that version, Proposition 3.1 (implicit function theorem for analytic functions, citing L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, Theorem 2.1.2), applied to $H^s$, which has the same zero set as $H$; Sec. 5.2, the paragraph after Definition 5.2: the implicit function theorem implies that $V$ is a complex manifold in some neighbourhood of every smooth point.
- R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge Studies in Advanced Mathematics 212, Cambridge University Press (2024), <https://doi.org/10.1017/9781108874144>; read in the authors' copy <https://acsvproject.com/PemantleWilsonMelczer23.pdf>, printed page numbers, §7.2, p. 198: the implicit function theorem shows that a smooth singular variety is a $(d-1)$-dimensional complex manifold; Lemma 7.6 and its proof sketch, pp. 198–199, for the forward implication.
