# Mykkeltveit's set is a minimum decycling set

This page concerns Mykkeltveit's choice of one rotation from each pure cycle of the complete de Bruijn graph of order $k$. It asks whether this set of $k$-mers meets every cycle of the graph and is as small as any set of nodes that does.

**Setting.** Let $\Sigma = \{0, 1, \dots, \sigma - 1\}$ (for DNA, $A = 0, C = 1, G = 2, T = 3$) and consider the complete de Bruijn graph of order $k$, whose nodes are all $k$-mers $x = x_0 x_1 \cdots x_{k-1}$ and whose arcs join $x$ to every $x_1 \cdots x_{k-1} a$ with $a \in \Sigma$. A *decycling set* is a set of nodes meeting every cycle; one of minimum size is a minimum decycling set (MDS). A *pure cycle* is the set of cyclic rotations of a $k$-mer; pure cycles partition the nodes, so an MDS has at least one node per pure cycle. The *Mykkeltveit embedding* of $x$ is

$$M(x) = \bigl(R(x), I(x)\bigr) = \Bigl(\sum_{i=0}^{k-1} x_i \cos\tfrac{2\pi i}{k},\; \sum_{i=0}^{k-1} x_i \sin\tfrac{2\pi i}{k}\Bigr),$$

and $x$ is *positive* if $I(x) > 0$. Within each pure cycle the positive rotations are consecutive, and either all rotations have $I = 0$ or the positive and negative blocks are separated by at most one zero rotation on each side. Rotations are compared lexicographically as digit strings over $0 < 1 < \dots < \sigma - 1$.

**Mykkeltveit's set.** $D_k$ contains, from each pure cycle, the first positive rotation in counterclockwise order, that is, the positive $x$ whose rotation $x' = x_{k-1} x_0 \cdots x_{k-2}$ has $I(x') \le 0$; from a pure cycle with all $I = 0$ it contains one representative (the lexicographically smallest rotation).

**Theorem.** $D_k$ is a minimum decycling set, with exactly one node per pure cycle.

## Depends on

- [Rotation orbit of a tuple](../../../../../Combinatorics/elementary-enumeration/necklaces-over-a-group-with-identity-product/tuple-rotation-orbit.md)
- [Fixed-length necklaces](../../../../../Combinatorics/elementary-enumeration/special-counting-sequences/necklace.md)

## Proof depends on

None.

## Expansion

Because a pure cycle contributes exactly one node, $|D_k|$ equals the number of conjugacy classes (necklaces), the classical lower bound for a decycling set; Mykkeltveit proved that this choice hits every cycle, not only the pure ones.

## Sources

- D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, "Efficient minimizer orders for large values of k using minimum decycling sets", *Genome Research* (2023), Methods, Preliminaries, *Minimum decycling sets*, credited there to Mykkeltveit (1972). <https://doi.org/10.1101/gr.277644.123> (PMC10538483)
