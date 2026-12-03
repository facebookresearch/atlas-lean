# A totally ramified extension meets the maximal unramified extension in the base

Let $K$ be a field complete for a discrete valuation, with valuation ring $\mathcal{O}_K$, $K^s$ a separable closure of $K$, and $K^{\mathrm{ur}}$ the maximal unramified subextension of $K^s/K$ relative to $\mathcal{O}_K$. Let $L \subseteq K^s$ be a finite extension of $K$ that is totally ramified, $e(L/K) = [L : K]$ as on [A totally ramified and an unramified extension meet in the base](../../../../../../../discriminants-ramification/maximal-unramified-subextension/inf-eq-bot-of-ramification-idx-eq-finran.md). Then $L \cap K^{\mathrm{ur}} = K$.

## Depends on

- [Maximal unramified subextension](../../../../../../../discriminants-ramification/maximal-unramified-subextension/maximal-unramified-subextension.md), for $K^{\mathrm{ur}}$
- [A totally ramified and an unramified extension meet in the base](../../../../../../../discriminants-ramification/maximal-unramified-subextension/inf-eq-bot-of-ramification-idx-eq-finran.md), for the setting and $e(L/K)$

## Proof depends on

- [Composita of finite unramified extensions](../../../../../../../discriminants-ramification/maximal-unramified-subextension/sup.md), for a finite compositum $E_1 \cdots E_n$ of finite unramified extensions being finite unramified
- [A totally ramified and an unramified extension meet in the base](../../../../../../../discriminants-ramification/maximal-unramified-subextension/inf-eq-bot-of-ramification-idx-eq-finran.md), for $L \cap E_1 \cdots E_n = K$

An element $x$ of $L \cap K^{\mathrm{ur}}$ lies in the compositum of finitely many finite unramified extensions $E_1, \dots, E_n$ of $K$ in $K^s$ (Mathlib's `IntermediateField.exists_finset_of_mem_iSup`), so $x \in L \cap E_1 \cdots E_n = K$.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.4.1, proof of Lemma 1.84, p. 33.
- J. S. Milne, *Algebraic Number Theory* (v3.08, 2020), <https://www.jmilne.org/math/CourseNotes/ANT.pdf>:
  Corollary 7.52, p. 128 (a finite subfield of $K^{\mathrm{al}}$ is unramified if and only if it lies in
  $K^{\mathrm{un}}$, for $K$ and its residue field perfect).
