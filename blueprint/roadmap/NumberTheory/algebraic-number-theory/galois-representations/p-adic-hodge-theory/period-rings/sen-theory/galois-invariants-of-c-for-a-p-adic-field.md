# Galois invariants of C for a p-adic field

This node is still to be broken down. It covers the Ax–Sen–Tate theorem for an arbitrary $p$-adic field. Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, a complete discretely valued field of characteristic $0$ whose residue field is perfect of characteristic $p$ (not necessarily finite), $\bar K$ an algebraic closure, $C$ its completion with the continuous action of $G_K$, $H$ a closed subgroup of $G_K$, and $L = \bar K^H$. Then $C^H = \hat L$, the closure of $L$ in $C$. In particular $C^{G_K} = K$, and if $H$ is open then $C^H = L$ is a finite extension of $K$. The page [Galois invariants of the p-adic complex numbers](../../../galois-invariants-of-the-p-adic-complex-numbers/README.md) treats $\mathbb{C}_p$ over finite extensions of $\mathbb{Q}_p$; this node is the form for a general $p$-adic field used by Sen's theory, for $H = G_{K_\infty}$ and its open subgroups.

## Proof depends on

- the Ax–Sen lemma, listed under Expansion

## Expansion

A good expansion states and links:

1. the Ax–Sen lemma in characteristic $0$ (Fontaine–Ouyang, Proposition 4.3): an element $\alpha \in \bar K$ can be approximated by an element $a$ of the relevant subfield $E$ with $v(\alpha - a) > \Delta_E(\alpha) - \frac{p}{(p-1)^2}v(p)$ ((4.3)), where $\Delta_E(\alpha)$ is the quantity Fontaine–Ouyang define just before Proposition 4.3; with Lemma 4.5, on roots of derivatives of a monic polynomial all of whose roots have valuation $\ge r$;
2. the deduction $C^H = \hat L$ from the Ax–Sen lemma (Fontaine–Ouyang, Proposition 4.9, (4.4)–(4.5), characteristic $0$ case; Brinon–Conrad, Proposition 2.1.2).

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  Proposition 4.3 (Ax–Sen's lemma, characteristic $0$ case) and Remark 4.4, p. 89 (the proof follows Ax); Lemma 4.5 (statement), p. 89; Proposition 4.9, p. 91 (for a closed subgroup $H$ of $G_K$ and $L = (K^s)^H$, $C^H = \hat L$ if $\operatorname{char} K = 0$; in particular $C^{G_K} = K$). Cited in §4.3 as "Ax-Sen's Lemma" (proof of Proposition 4.19, p. 98) and as Propositions 4.3 and 4.9 in the proof of Theorem 4.47, p. 108.
- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, 2009),
  <https://math.stanford.edu/~conrad/papers/notes.pdf>: Proposition 2.1.2, p. 12 ($C_K^H$ is the completion $\hat L$ of $L = \bar K^H$; for open $H$ it is the finite extension $\bar K^H$).
