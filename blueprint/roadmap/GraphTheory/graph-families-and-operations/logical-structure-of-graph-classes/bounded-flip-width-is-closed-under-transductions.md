# Bounded flip-width is preserved by first-order transductions

Classes of bounded flip-width are closed under all first-order redefinitions of adjacency, which in particular shows that they never encode all graphs.

**Theorem (Toruńczyk).** For every $q \ge 0$ there is a computable function $T_q \colon \mathbb{N} \to \mathbb{N}$ with the following property. Fix $r, c \ge 1$ and a first-order formula $\varphi(x, y)$ of quantifier rank $q$ in the signature of $c$-coloured graphs, and set $r' = 2^q \cdot r$. Then for every $c$-coloured graph $G$,

$$\mathrm{fw}_r(\varphi(G)) \le T_q\big(\mathrm{fw}_{r'}(G) \cdot c\big),$$

where $\varphi(G)$ is the [interpretation](first-order-transduction-of-graph-classes.md) of $G$ via $\varphi$, with the symmetrized edge formula $\varphi(u, v) \vee \varphi(v, u)$; moreover $T_0(k) = k$. In particular, if $\mathcal{C}$ has bounded [flip-width](flip-width.md), so does $\varphi(\mathcal{C})$.

**Corollaries.** If a class of bounded flip-width transduces a class $\mathcal{D}$, then $\mathcal{D}$ has bounded flip-width, since flip-width is monotone under induced subgraphs. Since the class of all graphs has unbounded flip-width, a class of bounded flip-width does not transduce the class of all graphs; by the [transduction characterization of monadic dependence](transduction-obstructions-for-monadic-stability-and-dependence.md), classes of bounded flip-width are monadically dependent.

**Background remarks (not part of the statement).** Consequences include bounded flip-width of every class of structurally bounded expansion, a class $\varphi(\mathcal{C})$ with $\mathcal{C}$ of bounded expansion. A graph class has *almost bounded flip-width* if for every $\varepsilon > 0$ and $r \in \mathbb{N}$, $\mathrm{fw}_r(G) \le O_{r, \varepsilon}(n^\varepsilon)$ for every $n$-vertex induced subgraph $G$ of a graph in the class; Toruńczyk conjectures that a graph class has almost bounded flip-width if and only if it is monadically dependent. The proof transfers flipper strategies using locality of first-order logic.

## Depends on

- [Flip-width](flip-width.md)
- [First-order transductions of graph classes](first-order-transduction-of-graph-classes.md)
- [Stable, dependent, monadically stable and monadically dependent classes](monadically-stable-and-monadically-dependent-classes.md)

## Proof depends on

- [Flip-width](flip-width.md)
- [First-order transductions of graph classes](first-order-transduction-of-graph-classes.md)
- [Transduction obstructions for monadic stability and dependence](transduction-obstructions-for-monadic-stability-and-dependence.md)

## Expansion

The two corollaries and the unboundedness of flip-width on all graphs (Corollary 5.23 of the source) need their own pages. The proof (Sections 8.2–8.3 of the source) needs Gaifman locality of first-order logic and the strategy-transfer lemmas.

## Sources

- S. Toruńczyk, "Flip-width: Cops and Robber on dense graphs", FOCS 2023, 663–700, [doi:10.1109/FOCS57990.2023.00045](https://doi.org/10.1109/FOCS57990.2023.00045); read in the full version [arXiv:2302.00352v3](https://arxiv.org/abs/2302.00352v3) (22 March 2024, [PDF](https://arxiv.org/pdf/2302.00352v3) and TeX source), whose numbering is cited here: Section 2, Theorem 2.9 and the paragraphs after it (structurally bounded expansion; monadic dependence; locality of first-order logic), the definition of almost bounded flip-width in Section 2; Section 8.1, Theorem 8.2 (with $r' := 2^q \cdot r$), Corollary 8.3 and Corollary 8.4 (with Corollary 5.23, the class of all graphs has unbounded flip-width); Section 10.1, Conjecture 10.7.
