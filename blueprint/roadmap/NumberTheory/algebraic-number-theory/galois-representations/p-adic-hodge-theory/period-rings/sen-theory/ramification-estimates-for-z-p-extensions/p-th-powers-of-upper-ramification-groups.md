# p-th powers of the upper ramification groups of a finite abelian p-extension

This node is still to be broken down. It covers Sen's comparison of $p$-th powers with the upper numbering, the class-field-theoretic input of Sen's filtration theorem. Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, a complete discretely valued field of characteristic $0$ whose residue field is perfect of characteristic $p$, $v_K$ its normalized valuation, and $L/K$ a totally ramified finite Galois extension whose group $G$ is an abelian $p$-group; put $e_G = v_K(p)$, and let $G^v$ be the ramification groups in the upper numbering of [Upper numbering of ramification groups](../../../../../discriminants-ramification/upper-numbering-of-ramification-groups.md). For a subgroup $H$ of $G$ write $H^p = \{s^p : s \in H\}$. Then

$$\begin{cases} (G^v)^p \subseteq G^{pv}, & \text{if } v \le \dfrac{e_G}{p-1}, \\ (G^v)^p = G^{v + e_G}, & \text{if } v > \dfrac{e_G}{p-1}. \end{cases} \qquad (1.59)$$

## Depends on

- [Upper numbering of ramification groups](../../../../../discriminants-ramification/upper-numbering-of-ramification-groups.md), for the groups $G^v$

## Proof depends on

- [Upper numbering of ramification groups](../../../../../discriminants-ramification/upper-numbering-of-ramification-groups.md), for the upper numbering of the extensions to which the proof reduces
- the reductions and the class field theory listed under Expansion

## Expansion

A good expansion states and links:

1. Fontaine–Ouyang, Lemma 1.84: for a totally ramified finite Galois extension $L/K$ with group $G$, the extension $L' = L\widehat{K^{\mathrm{ur}}}$ of $K' = \widehat{K^{\mathrm{ur}}}$ has group $G$, the residue field of $K'$ is algebraically closed, and the ramification groups of $L/K$ and $L'/K'$ coincide (a generator of $\mathcal{O}_L$ over $\mathcal{O}_K$ generates $\mathcal{O}_{L'}$ over $\mathcal{O}_{K'}$);
2. the reduction to a quasi-finite residue field in the proof of Proposition 1.85: an algebraically closed residue field $k$ is the algebraic closure of a quasi-finite field $k_0$, and there are a finite extension $K_1$ of $W(k_0)[1/p]$ inside $K$ and a finite totally ramified extension $L_1/K_1$ with $K/K_1$ unramified and $L_1K = L$, so that $\operatorname{Gal}(L_1/K_1) = \operatorname{Gal}(L/K)$ with the same ramification groups (Fontaine–Ouyang cite J.-P. Serre, *Local Fields*, Exercise 3, p. 192, and Lemma 7, p. 89, not read here);
3. Lemma 1.86, local class field theory over a complete discretely valued field with quasi-finite residue field: for an abelian extension $L/K$ with group $G$, the image of the unit group $U_K^n$ under the reciprocity map $K^\times \to G$ is dense in the $n$-th ramification group in the upper numbering (Fontaine–Ouyang cite Serre, *Local Fields*, Theorem 1, p. 228, not read here); [Local class field theory: the local Artin map](../../../../../../p-adic-numbers/local-class-field-theory.md) states the reciprocity law over finite extensions of $\mathbb{Q}_p$ only;
4. the $p$-th powers of principal units, $U_v^p \subseteq U_{pv}$ for $v \le e/(p-1)$ and $U_v^p = U_{v+e}$ for $v > e/(p-1)$, which Fontaine–Ouyang call well known.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.4.1, p. 32 (setting: $K$ a $p$-adic field, $L/K$ totally ramified Galois with group $G$, $e = e_G = v_K(p)$; following S. Sen, "Ramification in p-adic Lie extensions", Invent. Math. 17 (1972), 44–50, as cited by Fontaine–Ouyang); Lemma 1.84 with its proof, Proposition 1.85 ((1.59)) with its proof, and Lemma 1.86, p. 33.
