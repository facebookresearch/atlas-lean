# Composita of finite unramified extensions

This node is still to be broken down. Let $K$ be a field complete for a discrete valuation, with valuation ring $\mathcal{O}_K$, and $\Omega$ an algebraic extension of $K$. If $E_1$ and $E_2$ are finite extensions of $K$ in $\Omega$ that are finite unramified relative to $\mathcal{O}_K$, then so is their compositum $E_1 E_2$.

## Depends on

- [Finite unramified intermediate fields](../../../../../../../discriminants-ramification/maximal-unramified-subextension/is-finite-unramified.md), for finite unramified extensions

## Proof depends on

- the steps listed under Expansion

## Expansion

A good expansion states and links:

1. for a finite extension $E$ of $K$ in $\Omega$, with $\mathcal{O}_E$ the integral closure of $\mathcal{O}_K$ in $E$, $E$ is finite unramified relative to $\mathcal{O}_K$ if and only if the maximal ideal of $\mathcal{O}_K$ generates that of $\mathcal{O}_E$ and the residue field extension is separable (Mathlib's `Algebra.FormallyUnramified.iff_map_maximalIdeal_eq`), that is, if and only if condition (a) of [Characterization of unramified extensions of a complete DVR](../../../../../../../../../RingTheory/ramification/monogenic-extensions-of-discrete-valuation-rings/unramified-iff-exists-monogenic-separabl.md) holds for $\mathcal{O}_K \to \mathcal{O}_E$;
2. by (b) of that page, $\mathcal{O}_{E_2} = \mathcal{O}_K[\alpha]$ with the minimal polynomial $g$ of $\alpha$ over $\mathcal{O}_K$ separable modulo the maximal ideal; then $E_1 E_2 = E_1(\alpha)$, the minimal polynomial of $\alpha$ over $E_1$ is a monic factor of $g$ in $\mathcal{O}_{E_1}[X]$ and is separable modulo the maximal ideal of $\mathcal{O}_{E_1}$, and $\mathcal{O}_{E_1}[\alpha]$, being étale over $\mathcal{O}_{E_1}$, is integrally closed, hence equal to $\mathcal{O}_{E_1 E_2}$ and unramified over $\mathcal{O}_{E_1}$ by the same page;
3. $\mathcal{O}_{E_1 E_2}$ is then formally unramified over $\mathcal{O}_K$, being so over $\mathcal{O}_{E_1}$, which is so over $\mathcal{O}_K$ (Mathlib's `Algebra.FormallyUnramified.comp`).

## Sources

- J. S. Milne, *Algebraic Number Theory* (v3.08, 2020), <https://www.jmilne.org/math/CourseNotes/ANT.pdf>:
  proof of Proposition 7.50, p. 128 ("Then $K' \cdot K''$ is an unramified extension of $K$ (see 6.5 and
  6.6b)"), for $K$ and its residue field perfect, and footnote 10, p. 127, on the definition when the residue
  field is not perfect.
- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.3.2, p. 24, $K^{\mathrm{ur}}$ as a union of finite unramified extensions.
