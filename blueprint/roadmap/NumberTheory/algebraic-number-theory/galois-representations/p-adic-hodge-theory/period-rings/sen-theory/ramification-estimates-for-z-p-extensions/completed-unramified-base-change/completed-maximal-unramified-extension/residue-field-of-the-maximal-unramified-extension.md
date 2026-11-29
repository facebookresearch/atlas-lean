# The residue field of the maximal unramified extension

Let $K$ be a field complete for a discrete valuation, with valuation ring $\mathcal{O}_K$ and residue field $k$, $K^s$ a separable closure of $K$, and $K^{\mathrm{ur}}$ the maximal unramified subextension of $K^s/K$ relative to $\mathcal{O}_K$, with the valuation of [The valuation of the maximal unramified extension](valuation-of-the-maximal-unramified-extension.md), valuation ring $\mathcal{O}_{K^{\mathrm{ur}}}$ and maximal ideal $\mathfrak{m}_{K^{\mathrm{ur}}}$. Then the residue field $\mathcal{O}_{K^{\mathrm{ur}}}/\mathfrak{m}_{K^{\mathrm{ur}}}$ is a separable closure of $k$. In particular, if $k$ is perfect, it is an algebraic closure $\bar k$ of $k$.

## Depends on

- [The valuation of the maximal unramified extension](valuation-of-the-maximal-unramified-extension.md), for the valuation of $K^{\mathrm{ur}}$
- [Maximal unramified subextension](../../../../../../../discriminants-ramification/maximal-unramified-subextension/maximal-unramified-subextension.md), for $K^{\mathrm{ur}}$

## Proof depends on

- [Finite unramified intermediate fields](../../../../../../../discriminants-ramification/maximal-unramified-subextension/is-finite-unramified.md), for the separable residue field extension of a finite unramified extension

The residue field of $K^{\mathrm{ur}}$ is the union of the residue fields of the finite unramified extensions $L$ of $K$ in $K^s$, each of which is finite and separable over $k$, as $L/K$ is unramified. Conversely, every finite separable extension $k'$ of $k$ is the residue field of a finite unramified extension of $K$ in $K^s$: write $k' = k[a]$, lift the minimal polynomial of $a$ to a monic polynomial over $\mathcal{O}_K$, and take the root $\alpha$ with $\alpha \equiv a$ that Hensel's lemma gives, so that $K[\alpha]$ has residue field $k'$ (Milne, proof of Proposition 7.50). So the residue field of $K^{\mathrm{ur}}$ is separable over $k$ and contains every finite separable extension of $k$ in an algebraic closure, that is, it is a separable closure of $k$. Over $\mathbb{Q}$, at a prime $q$, `MathlibExt/RingTheory/Valuation/InertiaFixedField.lean` on `main` shows that the residue field of the inertia fixed field is algebraically closed.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.3.2, p. 24 ("The field $\bar k = \mathcal{O}_{K^{\mathrm{ur}}}/\mathfrak{m}_{K^{\mathrm{ur}}}$ is the algebraic closure of $k$", and $\operatorname{Gal}(K^{\mathrm{ur}}/K) = \operatorname{Gal}(\bar k/k)$).
- J. S. Milne, *Algebraic Number Theory* (v3.08, 2020), <https://www.jmilne.org/math/CourseNotes/ANT.pdf>:
  Proposition 7.50 with its proof, pp. 127–128 (the finite unramified extensions of $K$ in an algebraic extension correspond to the finite extensions of $k$ in its residue field, for $K$ and $k$ perfect), footnote 10, p. 127 (the same without perfectness, with unramified meaning ramification index $1$ and separable residue field extension), and Corollary 7.52, p. 128.
