# Equality of multiplicative orders in Albert’s Artin–Schreier tower

Fix a prime $p$ and an algebraic closure of $L_{-1}=\mathbb F_p$. Begin with $c_{-1}=a_{-1}=1$. For every $i\ge0$, choose $c_i$ in this closure and define $L_i$ and $a_i$ by

$$
c_i^p-c_i=a_{i-1},\qquad L_i=L_{i-1}(c_i),\qquad a_i=\left(\prod_{j=-1}^{i}c_j\right)^{p-1}.
$$

In this construction $[L_i:L_{i-1}]=p$ and $|L_i|=p^{p^{i+1}}$. For $j\ge0$ write $N_j=(p^{p^{j+1}}-1)/(p^{p^j}-1)$; then $|L_i^\times|=(p-1)N_0\cdots N_i$. For $u\in L_i^\times$, let $\operatorname{ord}(u)$ be the least positive $d$ with $u^d=1$.

**Cagliero–Herman–Szechtman, Theorem 4.5.** For each $i\ge0$,

$$
\operatorname{ord}(c_i)=\operatorname{ord}(a_i)\quad\Longleftrightarrow\quad(p,i)\ne(2,1).
$$

Both orders are taken in $L_i^\times$, not in its quotient by $L_{i-1}^\times$. The choice of parameters $a_i$ in the recursion is part of the theorem.

## Depends on

- [Every field has an algebraic closure](../../../extensions-and-closure/algebraic-closure-existence.md) supplies a common ambient field; at each step $c_i$ is a preimage of $a_{i-1}$ under [The Artin–Schreier map](../artin-schreier-map.md).
- [An Artin–Schreier polynomial splits or is irreducible](../irreducibility-or-complete-splitting.md) gives the degree-$p$ alternative when the parameter is not in the image of the Artin–Schreier map; the nonzero absolute trace in Lemma 2.4 rules out that image in this tower.
- [Order of an element of a group](../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md) applies to the two field units $c_i$ and $a_i$; neither order is an additive order or a field extension degree.

## Proof depends on

- By Lemmas 3.4–3.5, the [Norm as a product over the embeddings of a separable extension](../../../../RingTheory/algebras-and-differentials/norm-and-trace-of-algebras/norm-product-of-embeddings.md) for $L_i/L_{i-1}$ gives $c_i^{N_i}=a_{i-1}$, and raising either $c_i$ or $a_i$ to $N_0\cdots N_i$ gives $1$.
- Proposition 4.4 multiplies $\operatorname{ord}(a_{i-1})$ by the order of the coset of $c_i$ in $L_i^\times/L_{i-1}^\times$ to obtain $\operatorname{ord}(c_i)$; this is a [Quotient group by a normal subgroup](../../../../GroupTheory/group-basics/quotient-group.md) since field multiplication is commutative.
- For odd $p$, raising $c_0$ to the power $p-1$ preserves its order by the coprimality on p. 7; for $i\ge1$, equations (4.1)–(4.5) show that $\operatorname{ord}(a_i)$ has the same two factors as $\operatorname{ord}(c_i)$.
- Lemma 3.7 settles the first two binary levels and bounds the later orders, allowing equations (4.6)–(4.7) to remove a factor of three from the exponent in the comparison for $p=2$ and $i\ge2$.

## Expansion

Separate the base level from the two characteristic cases, and distinguish the order of a coset from the orders of the units being compared.

## Related results

- [A trace test for irreducibility after Artin–Schreier substitution](https://github.com/facebookresearch/atlas-lean/blob/39285cace90d7eb7dbf7712d33f59f1afb938d49/graph/roadmap/FieldTheory/galois-theory/additive-hilbert-s-theorem-90/irreducibility-after-artin-schreier-substitution.md) tests a composite polynomial for irreducibility rather than comparing orders of tower elements.
- [Generators of elementary abelian extensions for a prescribed additive polynomial](https://github.com/facebookresearch/atlas-lean/blob/7877e114af1b14cba19996ee48eeebf9062b4d23/graph/roadmap/FieldTheory/galois-theory/additive-hilbert-s-theorem-90/prescribed-additive-polynomial-generators.md) concerns the choice of a field generator with a prescribed additive part, not its multiplicative order.

## Sources

- Leandro Cagliero, Allen Herman and Fernando Szechtman, *Artin-Schreier towers of finite fields*, Finite Fields and Their Applications **106** (2025), article 102606, DOI `10.1016/j.ffa.2025.102606` (Zbl 1567.12010). Locators in [arXiv:2405.10159v3](https://arxiv.org/abs/2405.10159v3): recursion and (1.1)–(1.2) on p. 1; Lemma 2.4 and (2.3)–(2.4) on pp. 3–4; Lemmas 3.4–3.5 on p. 5; Lemma 3.7, Proposition 4.4 and Theorem 4.5 on p. 6; proof (4.1)–(4.7) on p. 7.
