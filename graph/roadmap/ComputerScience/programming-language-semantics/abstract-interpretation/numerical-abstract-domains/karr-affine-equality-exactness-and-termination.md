# Exactness and finite termination of Karr affine-equality analysis

Karr's affine-equality lattice over $\mathbb{K}^n$ has finite chain length at most $n + 1$ strict steps ($n + 2$ elements), guaranteeing finite-time Kleene convergence without widening, and its abstract join and affine-assignment transformers are sound and backward-complete on guard-free affine programs.

Let $\mathbb{K}$ be a field, $n \in \mathbb{N}$, and $\mathrm{Aff}(\mathbb{K}^n)$ the [Karr affine-equality abstract domain](karr-affine-equality-abstract-domain.md). For an affine assignment $x_k := c_0 + \sum_{j=1}^n c_j x_j$ ($c_0, c_1, \dots, c_n \in \mathbb{K}$), define the abstract transformer $T^\sharp(V) = \{x[x_k \mapsto c_0 + \sum_j c_j x_j] \mid x \in V\}$ (computed directly on the RREF constraint system by variable substitution when $c_k \neq 0$, and by projecting out $x_k$ and adjoining $x_k - \sum_{j \neq k} c_j x_j = c_0$ when $c_k = 0$), and for non-deterministic assignment $x_k := *$ define forget by eliminating $x_k$ (Gaussian elimination of $x_k$, then dropping the row that contains it). Then:

1. **Finite height and termination without widening.** Every strictly ascending chain $\emptyset = V_0 \subsetneq V_1 \subsetneq \cdots \subsetneq V_r$ in $\mathrm{Aff}(\mathbb{K}^n)$ satisfies $0 \le \dim(V_1) < \dim(V_2) < \cdots < \dim(V_r) \le n$, so any strictly ascending chain has at most $n + 1$ strict steps ($n + 2$ elements including $\emptyset$). Over a control-flow graph with $|L|$ program locations, [Kleene iteration under ACC](../../../../Order/fixed-points-domain-theory/kleene-iteration-under-the-ascending-chain-condi/lfp-eq-i-sup-iterate-of-well-founded-gt.md) stabilizes in at most $(n + 1)|L|$ strict updates without widening.
2. **Soundness and completeness on affine programs.** For every affine map $f : \mathbb{K}^n \to \mathbb{K}^n$ and every $S \subseteq \mathbb{K}^n$, $\mathrm{aff}(f(S)) = f(\mathrm{aff}(S))$, and for any sets $S_1, S_2 \subseteq \mathbb{K}^n$, $\mathrm{aff}(S_1 \cup S_2) = \mathrm{aff}(\mathrm{aff}(S_1) \cup \mathrm{aff}(S_2))$. Hence Karr's abstract join and affine-assignment transformers are sound and (backward) complete ($\alpha \circ F = F^\sharp \circ \alpha$); by [least-fixpoint transfer of complete abstractions](../../static-analysis/sound-optimal-and-complete-abstractions/sound-and-complete-abstractions-transfer-least-fix.md), on any affine program whose branches are non-deterministic (ignoring inequality guards), Karr's analysis computes the exact affine hull of all reachable concrete states at every control location.

## Remarks

Müller-Olm and Seidl apply the analysis to arbitrary programs "by ignoring the conditions at branchings and simulating input operations and non-affine right-hand sides in assignments through assignments of unknown values" (ICALP 2004, Section 1), and show that "a complete algorithmic treatment of positive affine guards is impossible" (Section 7).

## Depends on

- [Karr affine-equality abstract domain](karr-affine-equality-abstract-domain.md)
- [Sound and complete abstractions transfer least fixed points](../../static-analysis/sound-optimal-and-complete-abstractions/sound-and-complete-abstractions-transfer-least-fix.md)
- [Kleene iteration reaches the least fixed point under the ascending chain condition](../../../../Order/fixed-points-domain-theory/kleene-iteration-under-the-ascending-chain-condi/lfp-eq-i-sup-iterate-of-well-founded-gt.md)

## Proof depends on

- [Karr affine-equality abstract domain](karr-affine-equality-abstract-domain.md)
- [Sound and complete abstractions transfer least fixed points](../../static-analysis/sound-optimal-and-complete-abstractions/sound-and-complete-abstractions-transfer-least-fix.md)
- [Kleene iteration reaches the least fixed point under the ascending chain condition](../../../../Order/fixed-points-domain-theory/kleene-iteration-under-the-ascending-chain-condi/lfp-eq-i-sup-iterate-of-well-founded-gt.md)

## Sources

- M. Karr, "Affine relationships among variables of a program", *Acta Informatica* 6(2):133–151, 1976, Sections 3–4, <https://doi.org/10.1007/BF00268497>
- M. Müller-Olm and H. Seidl, "Precise interprocedural analysis through linear algebra", *Proceedings of the 31st ACM POPL*, 2004, pp. 330–341, Section 3, <https://doi.org/10.1145/964001.964029>
- M. Müller-Olm and H. Seidl, "A note on Karr's algorithm", *ICALP 2004*, LNCS 3142, Springer, 2004, pp. 1016–1027, Section 3 (the height of the lattice of affine spaces, Lemmas 1–3) and Section 7, <https://doi.org/10.1007/978-3-540-27836-8_85>
