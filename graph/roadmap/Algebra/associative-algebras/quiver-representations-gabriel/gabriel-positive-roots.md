# Gabriel’s positive-root correspondence

Let $k$ be a field, and let $Q$ be any orientation of a diagram of type $A_n$, $D_n$, $E_6$, $E_7$ or $E_8$. There are finitely many isomorphism classes of indecomposable finite-dimensional $k$-representations of $Q$. The map sending $V$ to its dimension vector $(\dim_k V_i)_i$ is a bijection from these classes to the positive roots in the vertex lattice of the diagram.

## Depends on

- [Finite Quiver](../../../AlgebraicGeometry/group-schemes/torsors-and-quotients/quiver-git/finite-quiver.md)
- [Representations](../../../CategoryTheory/triangulated-categories/derived-quiver-stability/representations.md)
- [Indecomposable quiver representations](indecomposable.md)
- [Dimension Vector](../../../CategoryTheory/triangulated-categories/derived-quiver-stability/dimension-vector.md)
- [Classification of the simply laced Dynkin diagrams](dynkin-diagrams.md)
- [Positive roots in the vertex lattice](positive-roots.md)

## Proof depends on

- [The sink and source maps of an indecomposable](incident-maps.md)
- [Undoing a reflection](undoing-reflection.md)
- [Reflection of an indecomposable](reflected-indecomposable.md)
- [Dimension vectors under reflection](reflected-dimension.md)

## Expansion

- Prove that every orientation $Q$ of a simply laced Dynkin diagram has no oriented cycles (used without proof in Krause, 2010, arXiv:0804.1428v2, Section 5.1, proof of Theorem 5.1.1, p. 17).
- Prove that every finite quiver without oriented cycles admits an admissible vertex ordering $i_1, \dots, i_n$, meaning each $i_p$ is a sink in $\sigma_{i_{p-1}} \cdots \sigma_{i_1} Q$ (Krause, 2010, arXiv:0804.1428v2, Section 3.1, Lemma 3.1.1, p. 8).
- Prove that for a simply laced Dynkin diagram with adjacency matrix $R$, each simple reflection $\sigma_i$ on $\mathbb{Z}^n$ preserves the symmetric bilinear form $B(x, y) = x^{\mathsf T}(2\operatorname{Id} - R)y$ (stated without proof in Krause, 2010, arXiv:0804.1428v2, Section 3.2, p. 8).
- Prove that for an orientation $Q$ of a simply laced Dynkin diagram with admissible vertex ordering $i_1, \dots, i_n$ and Coxeter transformation $c = \sigma_{i_n} \cdots \sigma_{i_1}$, for every $x \in \mathbb{Z}^n$ there exists $r \ge 0$ such that $c^r(x)$ is not positive (where $v \in \mathbb{Z}^n$ is positive if $v_j \ge 0$ for all $j$ and $v \ne 0$) (Krause, 2010, arXiv:0804.1428v2, Section 4.4, Lemma 4.4.4, p. 16).
- Prove that if $x$ is a positive root of a simply laced Dynkin diagram and $\sigma_i(x)$ is not positive for a vertex $i$, then $x = e_i$ (Krause, 2010, arXiv:0804.1428v2, Section 4.3, Lemma 4.3.2, p. 15).
- Prove that for any finite-dimensional indecomposable $k$-representation $X$ of $Q$ with dimension vector $x = \dim X$, writing $S_i^+$ and $S_i^-$ for the sink and source reflection functors ($F_i^+, F_i^-$ on the linked reflection pages), if $\tau = \sigma_{i_s} \cdots \sigma_{i_1}(\sigma_{i_n} \cdots \sigma_{i_1})^r$ is the shortest prefix making $\tau(x)$ not positive, then $S_{i_{s-1}}^+ \cdots S_{i_1}^+(S_{i_n}^+ \cdots S_{i_1}^+)^r X \cong S(i_s)$ (Krause, 2010, arXiv:0804.1428v2, Section 5.1, proof of Theorem 5.1.1, p. 17).
- Prove that for an indecomposable representation $X$ satisfying $S_{i_{s-1}}^+ \cdots S_{i_1}^+(S_{i_n}^+ \cdots S_{i_1}^+)^r X \cong S(i_s)$ with no shorter prefix annihilating $X$, one has $X \cong (S_{i_1}^- \cdots S_{i_n}^-)^r S_{i_1}^- \cdots S_{i_{s-1}}^- S(i_s)$ (Krause, 2010, arXiv:0804.1428v2, Section 5.1, proof of Theorem 5.1.1, p. 17).
- Prove that if $X$ is an indecomposable representation with shortest prefix $\tau = \sigma_{i_s} \cdots \sigma_{i_1}(\sigma_{i_n} \cdots \sigma_{i_1})^r$ making $\tau(\dim X)$ not positive, then $\dim X = (\sigma_{i_1} \cdots \sigma_{i_n})^r \sigma_{i_1} \cdots \sigma_{i_{s-1}}(e_{i_s})$ is a positive root (Krause, 2010, arXiv:0804.1428v2, Section 5.1, proof of Theorem 5.1.1, p. 17).
- Prove that for any positive root $x$, if $\tau = \sigma_{i_s} \cdots \sigma_{i_1}(\sigma_{i_n} \cdots \sigma_{i_1})^r$ is the shortest prefix making $\tau(x)$ not positive, then $\sigma_{i_{s-1}} \cdots \sigma_{i_1}(\sigma_{i_n} \cdots \sigma_{i_1})^r(x) = e_{i_s}$ (Krause, 2010, arXiv:0804.1428v2, Section 5.1, proof of Theorem 5.1.1, p. 17).
- Prove that for any positive root $x$ with shortest prefix $\tau = \sigma_{i_s} \cdots \sigma_{i_1}(\sigma_{i_n} \cdots \sigma_{i_1})^r$ making $\tau(x)$ not positive, the representation $X = (S_{i_1}^- \cdots S_{i_n}^-)^r S_{i_1}^- \cdots S_{i_{s-1}}^- S(i_s)$ is indecomposable with $\dim X = x$ (stated without proof in Krause, 2010, arXiv:0804.1428v2, Section 5.1, proof of Theorem 5.1.1, p. 17).
- Prove that a simply laced Dynkin diagram has only finitely many positive roots (Krause, 2010, arXiv:0804.1428v2, Section 4.3, Proposition 4.3.1(5), p. 15).

## Sources

- P. Etingof et al., *Introduction to Representation Theory*, Student Mathematical Library 59, authors’ book copy, §6.5, Definition 6.5.1 and Theorem 6.5.2, pp. 167–168; proof in §6.8, pp. 174–177. The ground-field convention is in §2.2, p. 8. (not read; unverified)
- H. Krause, [*Representations of quivers via reflection functors*](https://arxiv.org/pdf/0804.1428v2), Bielefeld course notes, arXiv:0804.1428v2, §5.1, Theorem 5.1.1, p. 17; the base field is arbitrary (§1, p. 1).
- M. Brion, [“Representations of quivers”](https://www-fourier.univ-grenoble-alpes.fr/~mbrion/notes_quivers_rev.pdf), in *Geometric Methods in Representation Theory I*, author’s copy, Introduction, pp. 1–2 (the root correspondence and its field range).
