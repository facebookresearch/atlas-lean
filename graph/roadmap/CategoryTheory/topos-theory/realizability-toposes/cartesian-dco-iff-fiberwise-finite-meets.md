# A DCO is cartesian exactly when its family fibration has finite meets stable under reindexing

Let $(A, F_A)$ be a [discrete combinatory object](discrete-combinatory-objects.md) with family fibration $\mathrm{fam}(A, F_A)\colon \mathbf{Set}^{\mathrm{op}} \to \mathbf{Ord}$, whose fiber over a set $I$ is the preorder $(A^I, \le)$ and whose reindexing along $u\colon J \to I$ sends $\varphi$ to $\varphi \circ u$.

**Lemma (Frey).** The DCO $(A, F_A)$ is cartesian if and only if, for every set $I$, the preorder $(A^I, \le)$ has a greatest element and binary meets, and for every function $u\colon J \to I$ the map $\varphi \mapsto \varphi \circ u$ from $A^I$ to $A^J$ sends greatest elements to greatest elements and binary meets to binary meets.

## Depends on

- [Discrete combinatory objects](discrete-combinatory-objects.md)

## Proof depends on

Dependencies not recorded.

## Expansion

A good expansion breaks down the proof. The source derives the equivalence from three facts: that the 2-functor $\mathrm{fam}(-)$ from DCOs to indexed preorders is a local equivalence, meaning that it induces equivalences of preorders between the DCO morphisms $(A, F_A) \to (B, F_B)$ and the indexed monotone maps $\mathrm{fam}(A, F_A) \to \mathrm{fam}(B, F_B)$, which it credits to the analogous result of Hofstra cited below for basic combinatory objects (not read; unverified); that $\mathrm{fam}(-)$ preserves finite 2-products, which it states without proof (p. 3); and that a cartesian indexed preorder is one whose fibers have finite meets stable under reindexing, which it also states without proof (p. 5).

## Sources

- J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl. Algebra 223(5) (2019) 2000–2014, [doi:10.1016/j.jpaa.2018.08.012](https://doi.org/10.1016/j.jpaa.2018.08.012) (not read; unverified); read in [arXiv:1404.6997v2](https://arxiv.org/abs/1404.6997v2), whose numbering and pages are cited: §2.1, pp. 4–5, with the facts about $\mathrm{fam}(-)$ before Definition 2.3 and its footnote 1, p. 3.
- P. J. W. Hofstra, *All realizability is relative*, Math. Proc. Cambridge Philos. Soc. 141 (2006), Proposition 3.1 (not read; unverified), which the source cites for basic combinatory objects.
