# (φ, Γ)-modules and p-adic differential equations

This node is still to be broken down, except for item 1 below, whose steps are the pages of [Steps of Fontaine's equivalence for étale (φ, Γ)-modules](phi-gamma-modules-proof/README.md). It covers the theory through which Berger proves the
[p-adic monodromy theorem](p-adic-monodromy-theorem.md): Fontaine's $(\varphi, \Gamma)$-modules, their
overconvergence, and the $p$-adic differential equations with Frobenius structure attached to de Rham
representations, with the quasi-unipotence theorem (Crew's conjecture).

A good expansion has pages for (item 1 has them already):

1. the field of norms $E$ of the cyclotomic tower, a field of characteristic $p$ whose absolute Galois group is
   identified with $H_K$, and Fontaine's equivalence between $p$-adic representations of $G_K$ and étale
   $(\varphi, \Gamma)$-modules over the characteristic-zero field $\operatorname{Frac} C(E)$, for a Cohen ring $C(E)$ of $E$
   (Fontaine–Ouyang, Chapter 5, Theorem 5.13, Definition 5.21, Theorem 5.22);
2. the overconvergence of $(\varphi, \Gamma)$-modules (Cherbonnier–Colmez) and the Robba ring, as used by Berger;
3. Berger's module $N_{\mathrm{dR}}(V)$ over $B^\dagger_{\mathrm{rig}, K}$ with its connection and Frobenius for a de Rham
   representation $V$, and the equivalence of its quasi-unipotence with the potential semistability of $V$
   (Berger 2002, introduction and §5, Corollaire 5.22);
4. the $p$-adic local monodromy theorem (Crew's conjecture): every $(\varphi, \partial)$-module over the Robba ring
   is quasi-unipotent, proved independently by André, Kedlaya and Mebkhout.

Item 1, from the steps (Fontaine–Ouyang, §§5.2–5.3): [the invariants of R under the Galois group of the cyclotomic extension of K_0](phi-gamma-modules-proof/h-invariants-of-r-for-the-cyclotomic-tower.md) (Theorem 5.12, from Proposition 5.9) and [Galois conjugates of uniformizers along the cyclotomic tower](phi-gamma-modules-proof/conjugates-of-uniformizers-along-the-cyclotomic-tower.md) (Lemma 5.14) give, with Lemma 5.15, [the Fontaine–Wintenberger theorem](phi-gamma-modules-proof/fontaine-wintenberger-theorem.md) (Theorem 5.13), $H_{K_0} \cong \operatorname{Gal}(E_0^s/E_0)$ for $E_0 = k((\pi))$; [unramified lifts](phi-gamma-modules-proof/unramified-lifts-of-separable-extensions-of-e0.md) (Proposition 5.20) build $\mathcal{E}_0^{\mathrm{ur}}$, and [the field ℰ_K](phi-gamma-modules-proof/the-field-e-k-of-the-cyclotomic-tower.md) ((5.24)–(5.25)) is the characteristic-zero field of item 1, with residue field $E_K$, Galois group $H_K$ and an action of $\Gamma_K$; [Fontaine's equivalence for étale φ-modules](period-rings/fontaine-etale-phi-module-equivalence.md) (Theorem 3.35) and Fontaine–Ouyang's Theorem 3.34 for $\mathbb{Z}_p$-representations, applied to $E_K$ and $H_K$, with [étale (φ, Γ)-modules](phi-gamma-modules-proof/etale-phi-gamma-modules.md) (Definition 5.21), gives [Fontaine's equivalence for étale (φ, Γ)-modules](phi-gamma-modules-proof/fontaine-equivalence-for-etale-phi-gamma-modules.md) (Theorem 5.22).

## Depends on

- [de Rham representations](de-rham-representations.md)
- [Semistable and potentially semistable representations](semistable-representations.md), for the potential semistability of item 3

## Proof depends on

- [Fontaine's ring R and its valuation](period-rings/ring-r-and-b-dr/the-ring-r.md), [The ring B_dR^+ is a complete discrete valuation ring with residue field C](period-rings/ring-r-and-b-dr/b-dr-plus.md), [Sen's operator of a C-representation](period-rings/sen-theory/sen-operator.md) and [Tate's normalized traces on a totally ramified Z_p-extension](period-rings/sen-theory/tate-normalized-traces.md), for the ring $R$, the field $B_{\mathrm{dR}}$ with its subrings and Sen's theory, from which Berger builds the rings and the modules $D_{\mathrm{Sen}}(V)$ and $D_{\mathrm{dif}}(V)$ of items 2 and 3 (Berger 2002, §§1–2 and 5.3)
- [Fontaine's equivalence for étale φ-modules](period-rings/fontaine-etale-phi-module-equivalence.md) (Theorem 3.35), for item 1, applied to $E_K$ and $H_K$
- [The invariants of R under the Galois group of an extension of K_0](phi-gamma-modules-proof/invariants-of-r-under-a-subgroup.md), for item 1
- [The invariants of R under the Galois group of the cyclotomic extension of K_0](phi-gamma-modules-proof/h-invariants-of-r-for-the-cyclotomic-tower.md), for item 1
- [Galois conjugates of uniformizers along the cyclotomic tower](phi-gamma-modules-proof/conjugates-of-uniformizers-along-the-cyclotomic-tower.md), for item 1
- [No separable extension inside the completed perfect closure](phi-gamma-modules-proof/no-separable-extension-in-the-completed-perfect-closure.md), for item 1
- [The Fontaine–Wintenberger theorem for the cyclotomic tower](phi-gamma-modules-proof/fontaine-wintenberger-theorem.md), for item 1
- [Unramified lifts of finite separable extensions of k((π))](phi-gamma-modules-proof/unramified-lifts-of-separable-extensions-of-e0.md), for item 1
- [The field ℰ_K and its Galois group H_K](phi-gamma-modules-proof/the-field-e-k-of-the-cyclotomic-tower.md), for item 1
- [Étale (φ, Γ)-modules](phi-gamma-modules-proof/etale-phi-gamma-modules.md), for item 1
- [Fontaine's equivalence for étale (φ, Γ)-modules](phi-gamma-modules-proof/fontaine-equivalence-for-etale-phi-gamma-modules.md), for item 1

## Expansion

A good expansion also states and links:

- items 2–4 of the list above, following Berger 2002 and the theorems of André, Kedlaya and Mebkhout. Item 1 is stated by the pages of the folder linked above, and the equivalence for étale φ-modules over $\mathcal{E}$ (Theorem 3.35) that it applies to $H_K$ is [Fontaine's equivalence for étale φ-modules](period-rings/fontaine-etale-phi-module-equivalence.md);
- Fontaine–Ouyang's Theorem 3.34 (p. 83), the equivalence between $\mathbb{Z}_p$-representations of $G$ and étale $\varphi$-modules over $\mathcal{O}_{\mathcal{E}}$, which the proof of Theorem 5.22 applies to $H_K$ (p. 129: "By Theorem 3.34, $\mathbf{M}$ defines an equivalence of categories");
- the step by which the proof of Lemma 5.14 applies the proof of Proposition 1.95 to the cyclotomic tower (Fontaine–Ouyang, p. 123: "This follows immediately from (1.53) and the proof of Proposition 1.95"), from a source that states it.

## Sources

- L. Berger, "Représentations p-adiques et équations différentielles", Invent. Math. 148 (2002), 219–284,
  author's version <https://perso.ens-lyon.fr/laurent.berger/articles/article02.pdf>: introduction (the module
  $N_{\mathrm{dR}}(V)$, the theorems of André, Kedlaya and Mebkhout, Théorème 0.7) and §5 (Corollaire 5.22).
- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  Chapter 5 ((φ, Γ)-modules; §§5.2–5.3, pp. 119–129, for item 1) and Remark 8.50.
