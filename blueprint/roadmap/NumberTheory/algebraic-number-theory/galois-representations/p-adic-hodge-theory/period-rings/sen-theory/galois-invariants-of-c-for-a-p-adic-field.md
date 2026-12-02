# Galois invariants of C for a p-adic field

**The Ax–Sen–Tate theorem** for a closed subgroup of the Galois group of a $p$-adic field. Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, a complete discretely valued field of characteristic $0$ whose residue field is perfect of characteristic $p$ (not necessarily finite), $\bar K$ an algebraic closure, $C$ its completion with the continuous action of $G_K$, $H$ a closed subgroup of $G_K$, and $L = \bar K^H$. Then $C^H = \hat L$, the closure of $L$ in $C$.

For $H = G_K$ this gives $C^{G_K} = K$, as $L = K$ is complete. For $\mathbb{C}_p$ and $K$ finite over $\mathbb{Q}_p$ inside $\bar{\mathbb{Q}}_p$, that case is [The Ax–Sen–Tate theorem](../../../galois-invariants-of-the-p-adic-complex-numbers/fixed-points-eq-range.md), $\mathbb{C}_p^{\operatorname{Gal}(\bar{\mathbb{Q}}_p/K)} = K$, and in elementwise form [The Ax–Sen–Tate theorem](../../../galois-invariants-of-the-p-adic-complex-numbers/forall-completion-galois-eq-self-iff-mem.md). As an isomorphism of $\mathbb{Q}_p$-algebras from $K$ onto $\mathbb{C}_p^{\operatorname{Gal}(\bar{\mathbb{Q}}_p/K)}$ induced by the inclusion, this case is [$\mathbb{C}_p^{G_K} \cong K$](../../galois-fixed-subalgebra-equiv.md). For open $H$, $L$ is a finite extension of $K$, hence complete, and $C^H = L$. Sen's theory uses the theorem for $H = G_{K_\infty}$ and its open subgroups.

The proof, Fontaine–Ouyang's for Proposition 4.9 and Brinon–Conrad's for Proposition 2.1.2: as $G_K$ acts on $C$ by isometries, $\hat L \subseteq C^H$. Conversely, for $x \in C^H$ choose $x_n \in \bar K$ with $v(x - x_n) \ge n$; then $v(g(x_n) - x_n) \ge n$ for $g \in H$, and the conjugates of $x_n$ over $L$ are the $g(x_n)$, $g \in H$, since $H = \operatorname{Gal}(\bar K/L)$ for a closed subgroup $H$; so $\Delta_L(x_n) \ge n$, the [Ax–Sen lemma](ax-sen-lemma/ax-sen-lemma-in-characteristic-zero.md) gives $a_n \in L$ with $v(x_n - a_n) > n - \frac{p}{(p-1)^2}v(p)$, and $a_n \to x$. The Galois correspondence for closed subgroups is in Mathlib as `InfiniteGalois.fixingSubgroup_fixedField` and `InfiniteGalois.fixedField_fixingSubgroup`, the density of $\bar K$ in its completion as `UniformSpace.Completion.denseRange_coe`, and the completeness of a finite-dimensional space over a complete field as `FiniteDimensional.completeSpace`. For $\mathbb{C}_p$ and an intermediate field $F$ of $\bar{\mathbb{Q}}_p/\mathbb{Q}_p$, the closure form $\mathbb{C}_p^{\operatorname{Gal}(\bar{\mathbb{Q}}_p/F)} = \hat F$ is [Forall smul eq self iff mem closure](../../../../../not-yet-classified/cyclotomic-eigenspace-vanishing/forall-smul-eq-self-iff-mem-closure.md), proved from Ax's approximation over intermediate fields of $\bar{\mathbb{Q}}_p/\mathbb{Q}_p$, [Exists mem intermediate Field norm sub le mul of forall norm alg Equiv sub le](../../../../../not-yet-classified/cyclotomic-eigenspace-vanishing/exists-mem-intermediate-field-norm-sub-l.md).

## Depends on

None among the pages.

## Proof depends on

- [The Ax–Sen lemma in characteristic 0](ax-sen-lemma/ax-sen-lemma-in-characteristic-zero.md), for the elements $a_n \in L$ approximating $x_n$
- the isometric action of $G_K$ on $C$ extending its action on $\bar K$, the density of $\bar K$ in $C$, the Galois correspondence for closed subgroups of $G_K$ and the completeness of finite extensions of $K$, in Mathlib as named above

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §4.1, p. 87 (the setting: $K$ complete nonarchimedean, $C$ the completion of $K^s$); (4.1)–(4.2), p. 88; Proposition 4.3 (Ax–Sen's lemma, characteristic $0$ case), p. 89; Question 4.8 and Proposition 4.9 ((4.4)–(4.5); for a closed subgroup $H$ of $G_K$ and $L = (K^s)^H$, $C^H = \hat L$ if $\operatorname{char} K = 0$; in particular $C^{G_K} = K$), p. 91, with its proof, pp. 91–92.
- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, 2009),
  <https://math.stanford.edu/~conrad/papers/notes.pdf>: Proposition 2.1.2 with its proof, p. 12 ($C_K^H$ is the completion $\hat L$ of $L = \bar K^H$; for open $H$ it is the finite extension $\bar K^H$; the proof uses Ax's lemma, "[2, Prop. 1]", in the form $v(x_n - y_n) \ge n - p/(p-1)^2$).
