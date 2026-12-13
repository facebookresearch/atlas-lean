# When the two brace laws give the same element orders

In a **left brace** $B$, addition makes $B$ an abelian group, multiplication makes it a group, and $a\cdot(b+c)=a\cdot b-a+a\cdot c$ for all $a,b,c\in B$ (Bachiller, Definition 2.1). The additive zero is also the multiplicative identity. Denote the order of $x$ under addition by $o_+(x)$ and its order under multiplication by $o_{\cdot}(x)$.

**Theorem (Bachiller, 2.5).** Suppose $B$ is finite and $p$ is prime. Assume that for some $m\ge1$ and positive integers $\alpha_1\le\cdots\le\alpha_m$ its additive group has the decomposition

$$(B,+)\cong\prod_{i=1}^{m}\mathbb Z/p^{\alpha_i}\mathbb Z.$$

If $m+2\le p$, then $o_+(x)=o_{\cdot}(x)$ for every $x\in B$. Under the same bound, if multiplication is commutative, there is a group isomorphism between $(B,+)$ and $(B,\cdot)$; the isomorphism need not be the identity map.

In particular, if $|B|=p^n$ and $n+2\le p$, the two orders agree for every element. For a nontrivial brace in this case, $n=\sum_i\alpha_i\ge m$; in the trivial brace the sole element has order one for both laws.

## Depends on

- [Skew brace](../is-skew-brace.md) describes the compatibility of the two laws; Bachiller assumes in addition that the additive law is commutative, but does not assume a right brace law.
- [Order of an element of a group](../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md) gives the least positive $r$ with $x^r=0$ for multiplication in this brace, or $rx=0$ in additive notation.
- [Invariant factor decomposition of finite abelian groups](../../../../GroupTheory/abelian-groups/structure-of-finitely-generated-abelian-groups/equiv-direct-sum-invariant-factors-of-fi.md) describes the cyclic factors: in a finite abelian $p$-group each nontrivial factor has order a positive power of $p$, and $m$ counts the factors, not the sum of their exponents.

## Proof depends on

- With $\lambda_a(b)=a\cdot b-a$, Proposition 2.4 embeds the multiplicative group in the [Holomorph of a group](../../../../GroupTheory/automorphisms/automorphism-groups/elementary-examples-and-holomorphs/holomorph-of-a-group.md) for the additive law by $a\mapsto(a,\lambda_a)$, expressing the brace powers through additive automorphisms (p. 5).
- Lemma 2.5.1 gives multiplicative order $p$ for each nonzero element of the additive $p$-torsion subbrace, and Lemma 2.5.2 uses unipotence modulo $p$ to control powers of $\lambda_a-1$ in higher layers (pp. 5–6).
- The expansion of $a^p$ and the filtration by powers of $\lambda_a-1$ show that taking a multiplicative $p$th power lowers additive order from $p^{i+1}$ to exactly $p^i$ for $i\ge1$, yielding equality of the orders by induction and, in the abelian case, identical cyclic factor types from the counts of elements killed by each $p^i$ (pp. 6–7).

## Expansion

Formalize the two group structures on a common carrier, the comparison of their exact-order layers, and the isomorphism conclusion with its additional commutativity hypothesis.

## Related results

- [Recovering the second group law from a regular subgroup](https://github.com/facebookresearch/atlas-lean/blob/c7f84fd7654a879340986c59ad8bd41d5e75788c/graph/roadmap/Algebra/nonassociative-algebras/skew-braces/constructing-skew-braces-from-regular-subgroups/recovering-the-second-group-law.md) (#44657) reconstructs multiplication from a regular subgroup of a holomorph; it does not compare the two orders at a given element.

## Sources

- David Bachiller, [*Counterexample to a conjecture about braces*](https://doi.org/10.1016/j.jalgebra.2016.01.011), *Journal of Algebra* **453** (2016), 160–176. Locators for [arXiv:1507.02137v2](https://arxiv.org/abs/1507.02137v2): Definition 2.1 p. 3; Proposition 2.4 and Theorem 2.5 p. 5; Lemmas 2.5.1–2.5.2 and the proof of Theorem 2.5 pp. 5–7.
