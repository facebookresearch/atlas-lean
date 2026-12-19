# Lifting the polydegree ideal condition by one variable

Let $d,e\ge2$ be integers. In $\mathbb Q[x_1,\ldots,x_e]$, use the [polydegree coefficient data](polydegree-ideal-condition.md) to form the full ideal $I_{d,e}=(g_{d,e},\ldots,g_{d+e-1,e})$, the shorter ideal $J_{d,e}=(g_{d,e},\ldots,g_{d+e-2,e})$, and the determinant $a_{d,e}$.

**Lemma 12 (Lewis–Perry–Straub).** Suppose that $\operatorname{PIC}(d,e-1)$ holds in $\mathbb Q[x_1,\ldots,x_{e-1}]$ and that

$$
x_e\in\sqrt{I_{d,e}},\qquad x_e\in\sqrt{J_{d,e}+(a_{d,e})}.
$$

Then $\operatorname{PIC}(d,e)$ holds in $\mathbb Q[x_1,\ldots,x_e]$.

The reduction used in the proof is to set $x_e=0$. The terms of $g_{n,e}$ that survive are exactly those indexed by tuples with last entry zero, so the resulting polynomial is $g_{n,e-1}$ (§3.1, p. 9, proof of Lemma 12).

## Depends on

- [The polydegree ideal condition](polydegree-ideal-condition.md) defines $\operatorname{PIC}(d,e)$, the two ideals, and the determinant.
- [Radical of an ideal](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/radical-of-ideal.md) gives the two membership tests for $x_e$.

## Sources

- Drew Lewis, Kaitlyn Perry and Armin Straub, [*An algorithmic approach to the Polydegree Conjecture for plane polynomial automorphisms*](https://doi.org/10.1016/j.jpaa.2019.04.002), *J. Pure Appl. Algebra* **223** (2019), no. 12, 5346–5359. [arXiv:1809.09681v1](https://arxiv.org/pdf/1809.09681v1), §3.1, p. 9, Lemma 12 and its proof.
