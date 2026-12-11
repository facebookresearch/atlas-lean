# Noether's formula for curves over $\overline{\mathbb{Q}}$

Let $X$ be a smooth projective connected curve over $\overline{\mathbb{Q}}$ of genus $g \ge 1$, with
Faltings height $h_{\mathrm{Fal}}(X)$ and the
[Arakelov invariants](arakelov-invariants-of-a-curve.md) $e(X)$, $\Delta(X)$ and
$\delta_{\mathrm{Fal}}(X)$. Then

$$12 \, h_{\mathrm{Fal}}(X) = e(X) + \Delta(X) + \delta_{\mathrm{Fal}}(X) - 4g \log(2\pi).$$

It is Moret-Bailly's arithmetic Noether formula for the semistable minimal regular model
$\mathcal{X}$ of $X$ over the ring of integers of a number field $K$, divided by $[K : \mathbb{Q}]$:
the degree of $\det Rp_* \omega = \det p_* \omega$ with its canonical metrics is $[K : \mathbb{Q}] \,
h_{\mathrm{Fal}}(X)$, the self-intersection $(\omega \cdot \omega)$ is $[K : \mathbb{Q}] \, e(X)$,
$\sum_b \delta_b \log \mathbf{N}(b) = [K : \mathbb{Q}] \, \Delta(X)$, and $\sum_\sigma \delta_\sigma =
[K : \mathbb{Q}] \, \delta_{\mathrm{Fal}}(X)$, Faltings' invariant being defined in both sources as
the constant $\delta$ with $\lVert u(L) \rVert = e^{\delta/8}$.

## Depends on

- [Arakelov invariants of a curve over $\overline{\mathbb{Q}}$](arakelov-invariants-of-a-curve.md)

## Proof depends on

- [The arithmetic Noether formula](noether-formula-proof/arithmetic-noether-formula.md), applied to
  the semistable minimal regular model of $X$

## Sources

- A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra Number Theory 8 (2014), 89–140, <https://doi.org/10.2140/ant.2014.8.89>, Lemma 2.4.7 (Noether formula), p. 102, with the invariants of §2.3, pp. 97–98. Javanpeykar cites Moret-Bailly's Théorème 2.2; the arithmetic formula is Moret-Bailly's Théorème 2.5, deduced from Théorèmes 2.1 and 2.2.
- L. Moret-Bailly, *La formule de Noether pour les surfaces arithmétiques*, Invent. Math. 98 (1989), 491–498, <https://doi.org/10.1007/BF01393833>, §2.4 and Théorème 2.5, p. 496, and the definition of $\delta$, pp. 493–494.
