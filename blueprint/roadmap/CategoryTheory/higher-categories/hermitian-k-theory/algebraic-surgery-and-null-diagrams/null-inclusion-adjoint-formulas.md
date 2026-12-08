# Adjoints of the Null inclusion

Let $(\mathcal C,Q)$ be a Poincaré $\infty$-category and fix $n\ge0$.
On underlying stable categories let $e_n:\mathrm Q_{n+1}(\mathcal C,Q)\to\mathcal C$
be evaluation at the initial vertex, $e_n(X)=X_{0\le0}$. Write
$\mathrm{Null}_n(\mathcal C,Q)$ for its kernel, the full subcategory of
objects with $X_{0\le0}\simeq0$, and $i_n$ for its inclusion. Write
$g_n\dashv e_n\dashv h_n$
for the adjoints of this evaluation given by initial-vertex left and right
Kan extension. The left and right adjoints of $i_n$ at this degree are

$$\begin{aligned}
\ell_n(X)&=\operatorname{cof}\bigl(g_n(X_{0\le0})\to X\bigr),\\
r_n(X)&=\operatorname{fib}\bigl(X\to h_n(X_{0\le0})\bigr).
\end{aligned}$$

## Proof sketch

The evaluation fits into the split Poincaré–Verdier sequence with kernel
$\mathrm{Null}_n$. The Kan extensions are fully faithful, so the cofibre of
the counit of $g_n\dashv e_n$ and the fibre of the unit of $e_n\dashv h_n$
have zero evaluation. The split-sequence adjoint formulas give
$\ell_n\dashv i_n\dashv r_n$ in the underlying stable categories.

## Depends on

- [Dual adjoints of a raw split Verdier sequence](../categorical-thom-and-pairing-duality/raw-split-verdier-dual-adjoint-sequence.md)
- [Poincaré stages and transition maps of hermitian Q](../hermitian-diagrams-and-cobordism/hermitian-q-poincare-stages.md)
- [The split Poincaré–Verdier criterion](../poincare-verdier-sequences/split-poincare-verdier-criterion.md)

## Expansion

1. Construct the actual source-native coherent categories and functors and prove the stated comparison; preserve all generic infinity-category, spectrum-model and raw quotient assumptions.

## Sources

- Calmès et al., *Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity*, Acta Mathematica 235 (2025), 149–400 — [published edition](https://doi.org/10.4310/acta.2025.n235.n2.a1), Definition 2.4.4 and the following adjoint formulas (pp. 239–240), using Lemma 2.2.6 (p. 229) for the split sequence and Remark A.2.9 (p. 358) for the adjoints. The corresponding locators in [arXiv:2009.07224v5](https://arxiv.org/abs/2009.07224v5) are Definition 2.4.4 and the following formulas, pp. 53–54.
