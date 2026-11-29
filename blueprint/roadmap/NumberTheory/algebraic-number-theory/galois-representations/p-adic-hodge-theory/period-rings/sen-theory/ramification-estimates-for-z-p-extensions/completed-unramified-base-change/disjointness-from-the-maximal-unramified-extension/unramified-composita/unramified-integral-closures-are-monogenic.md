# Unramified integral closures are monogenic with invertible derivative

Let $K$ be a field complete for a discrete valuation, with valuation ring $\mathcal{O}_K$, and $\Omega$ an algebraic extension of $K$. For a finite extension $E$ of $K$ in $\Omega$ write $\mathcal{O}_E$ for the integral closure of $\mathcal{O}_K$ in $E$, a discrete valuation ring finite over $\mathcal{O}_K$. If $E$ is finite unramified relative to $\mathcal{O}_K$, then there is $\beta \in \mathcal{O}_E$ with $\mathcal{O}_E = \mathcal{O}_K[\beta]$ such that $g'(\beta)$ is a unit of $\mathcal{O}_E$, where $g \in \mathcal{O}_K[X]$ is the minimal polynomial of $\beta$ over $\mathcal{O}_K$.

## Depends on

- [Finite unramified intermediate fields](../../../../../../../../discriminants-ramification/maximal-unramified-subextension/is-finite-unramified.md), for finite unramified extensions

## Proof depends on

- [The extended maximal ideal is a power of the maximal ideal](../../../../../../../../../../RingTheory/ramification/ramification-index-and-inertia-degree/map-maximal-ideal-eq-pow-ramification-id.md), for $e(E/K) = 1$
- [Characterization of unramified extensions of a complete DVR](../../../../../../../../../../RingTheory/ramification/monogenic-extensions-of-discrete-valuation-rings/unramified-iff-exists-monogenic-separabl.md), for a generator whose minimal polynomial has separable reduction

As $\mathcal{O}_E$ is formally unramified over $\mathcal{O}_K$, the maximal ideal of $\mathcal{O}_K$ generates that of $\mathcal{O}_E$ and the residue field $k_E$ of $\mathcal{O}_E$ is separable over the residue field $k$ of $\mathcal{O}_K$ (Mathlib's `Algebra.FormallyUnramified.iff_map_maximalIdeal_eq`). So $e(E/K) = 1$, and the rank $[E : K]$ of $\mathcal{O}_E$ over $\mathcal{O}_K$, which is $e(E/K)\,[k_E : k]$ as the maximal ideal of $\mathcal{O}_E$ is the only prime of $\mathcal{O}_E$ over that of $\mathcal{O}_K$ (Mathlib's `Ideal.sum_ramification_inertia_eq_finrank`), equals $[k_E : k]$. The characterization then gives $\beta$ with $\mathcal{O}_E = \mathcal{O}_K[\beta]$ such that the reduction $\bar g \in k[X]$ of $g$ is separable. As the residue $\bar\beta$ of $\beta$ is a root of $\bar g$, $\bar g'(\bar\beta) \neq 0$ (Mathlib's `Polynomial.Separable.aeval_derivative_ne_zero`), so $g'(\beta)$ is not in the maximal ideal of $\mathcal{O}_E$ and is a unit.

## Sources

- J. S. Milne, *Algebraic Number Theory* (v3.08, 2020), <https://www.jmilne.org/math/CourseNotes/ANT.pdf>:
  proof of Proposition 7.50, p. 128 (for $k' = k[a]$, a root $\alpha$ of a monic lift of the minimal polynomial of
  $a$ with $\alpha \equiv a$ gives $K' = K[\alpha]$ with residue field $k'$), footnote 10, p. 127 (unramified meaning
  ramification index $1$ and separable residue field extension), and Corollary 7.42, p. 124 ($n = ef$).
