# Trace of powers of the maximal ideal

Let $L/K$ be a finite extension of $p$-adic fields in the sense of Fontaine–Ouyang (complete discretely valued fields of characteristic $0$ whose residue fields are perfect of characteristic $p$), with rings of integers $\mathcal{O}_K \subseteq \mathcal{O}_L$, maximal ideals $\mathfrak{m}_K$, $\mathfrak{m}_L$ and ramification index $e$. The different $\mathfrak{D}_{L/K}$ is the inverse of the fractional ideal

$$\mathfrak{D}_{L/K}^{-1} = \{x \in L : \operatorname{Tr}_{L/K}(xy) \in \mathcal{O}_K \text{ for all } y \in \mathcal{O}_L\};$$

write $\mathfrak{D}_{L/K} = \mathfrak{m}_L^m$. Then for every integer $n$,

$$\operatorname{Tr}_{L/K}(\mathfrak{m}_L^n) = \mathfrak{m}_K^r, \qquad r = \lfloor (m+n)/e \rfloor,$$

the largest integer $\le (m+n)/e$.

The proof rests on Fontaine–Ouyang's Proposition 1.77: for fractional ideals $\mathfrak{a}$ of $K$ and $\mathfrak{b}$ of $L$, $\operatorname{Tr}_{L/K}(\mathfrak{b}) \subseteq \mathfrak{a}$ if and only if $\mathfrak{b} \subseteq \mathfrak{a}\,\mathfrak{D}_{L/K}^{-1}$. As $\operatorname{Tr}_{L/K}$ is $\mathcal{O}_K$-linear, $\operatorname{Tr}_{L/K}(\mathfrak{m}_L^n)$ is a fractional ideal of $K$, and with $\mathfrak{b} = \mathfrak{m}_L^n$, $\mathfrak{a} = \mathfrak{m}_K^r$ the criterion reads $\mathfrak{m}_L^n \subseteq \mathfrak{m}_L^{er - m}$, that is $r \le (m+n)/e$. Mathlib states the case $\mathfrak{a} = \mathcal{O}_K$ of Proposition 1.77 for Dedekind domains: `FractionalIdeal.mem_dual` and `FractionalIdeal.le_dual_iff` describe the trace dual `FractionalIdeal.dual` of a fractional ideal, and `coeIdeal_differentIdeal` identifies the different `differentIdeal` with the inverse of the dual of $1$; the general case follows by multiplying with a generator of $\mathfrak{a}^{-1}$.

## Depends on

None among the pages; the different and the trace are in Mathlib.

## Proof depends on

None among the pages.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.3.5, Definition 1.76 ((1.48)) and Proposition 1.77 with its proof, p. 30; Corollary 1.79 with its proof, p. 31.
