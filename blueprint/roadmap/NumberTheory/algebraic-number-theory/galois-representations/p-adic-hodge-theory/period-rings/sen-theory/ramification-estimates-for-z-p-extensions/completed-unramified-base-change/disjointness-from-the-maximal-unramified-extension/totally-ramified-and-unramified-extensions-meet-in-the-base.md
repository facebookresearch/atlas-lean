# A totally ramified and an unramified extension meet in the base

Let $K$ be a field complete for a discrete valuation, with valuation ring $\mathcal{O}_K$, and $\Omega$ an algebraic extension of $K$. For a finite extension $E$ of $K$ in $\Omega$ write $\mathcal{O}_E$ for the integral closure of $\mathcal{O}_K$ in $E$, a discrete valuation ring finite over $\mathcal{O}_K$, and $e(E/K)$ for the ramification index of its maximal ideal over that of $\mathcal{O}_K$. Let $L$ and $M$ be finite extensions of $K$ in $\Omega$ such that $L/K$ is totally ramified, $e(L/K) = [L : K]$, and $M$ is finite unramified relative to $\mathcal{O}_K$. Then $L \cap M = K$.

## Depends on

- [Finite unramified intermediate fields](../../../../../../../discriminants-ramification/maximal-unramified-subextension/is-finite-unramified.md), for the unramified extension $M$

## Proof depends on

Let $E = L \cap M$. Ramification indices multiply in towers (Mathlib's `Ideal.ramificationIdx_tower`), and $e(F'/F) \le [F' : F]$ for finite extensions $F \subseteq F'$ in $\Omega$, as $[F' : F] = e f$ with $f$ the residue degree. So $[L : K] = e(L/K) = e(L/E)\, e(E/K) \le [L : E]\, e(E/K)$, that is, $[E : K] \le e(E/K)$. As $\mathcal{O}_M$ is formally unramified over $\mathcal{O}_K$, the maximal ideal of $\mathcal{O}_K$ generates that of $\mathcal{O}_M$ (Mathlib's `Algebra.FormallyUnramified.iff_map_maximalIdeal_eq`), so $1 = e(M/K) = e(M/E)\, e(E/K)$ and $e(E/K) = 1$. Hence $[E : K] = 1$.

## Sources

- J. S. Milne, *Algebraic Number Theory* (v3.08, 2020), <https://www.jmilne.org/math/CourseNotes/ANT.pdf>:
  Corollary 7.42 and the paragraph after it, p. 124 ($n = ef$ for a finite extension of a complete discretely
  valued field; totally ramified when $e = n$, unramified when $f = n$).
- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.4.1, proof of Lemma 1.84, p. 33.
