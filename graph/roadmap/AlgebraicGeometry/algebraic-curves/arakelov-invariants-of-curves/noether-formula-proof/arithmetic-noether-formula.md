# The arithmetic Noether formula

Let $K$ be a number field with ring of integers $R$, $B = \operatorname{Spec} R$, and $X_K$ a smooth
projective geometrically connected curve over $K$ of genus $g \ge 1$ that has a semistable minimal
regular model $p \colon X \to B$: an integral regular flat projective $B$-scheme of relative
dimension $1$ with geometrically connected fibres and generic fibre $X_K$, whose geometric fibres
are reduced with only ordinary double points (semistable), and which contains no exceptional
divisor (minimal). For a closed point $b$ of $B$ let $\delta_b(X)$ be the
number of singular points of the geometric fibre $X_{\bar b}$ and $\mathbf{N}(b)$ the cardinality of
the residue field $\kappa(b)$; for an embedding $\sigma \colon K \to \mathbb{C}$ let $\delta_\sigma(X)
= \delta(X_\sigma)$ be Faltings' invariant of the complex curve $X_\sigma$. Put $\omega =
\omega_{X/B}$, give $\det Rp_* \omega$ its canonical metrics, and let $(\omega \cdot \omega)$ be the
Arakelov self-intersection of $\omega$. Then

$$12 \deg(\det Rp_* \omega) = (\omega \cdot \omega) + \sum_b \delta_b(X) \log \mathbf{N}(b) +
\sum_\sigma \delta_\sigma(X) - 4g [K : \mathbb{Q}] \log 2\pi,$$

where $b$ runs over the closed points of $B$ and $\sigma$ over the embeddings of $K$ into
$\mathbb{C}$.

## Depends on

None among the pages.

## Proof depends on

- [Mumford's isomorphism](mumford-isomorphism.md), pulled back along the classifying map of $X$
- [The norm of Mumford's isomorphism](norm-of-the-mumford-isomorphism.md)

The other inputs are listed under Expansion.

## Expansion

This node is still to be broken down. A good expansion states and links the translation that
Moret-Bailly takes from Faltings ("comme dans [F]"): the arithmetic degree of the pulled-back
Deligne pairing $\langle \omega, \omega \rangle$ with its metric is $(\omega \cdot \omega)$, and the
pulled-back divisor $\Delta$ contributes $\sum_b \delta_b(X) \log \mathbf{N}(b)$.

## Sources

- L. Moret-Bailly, *La formule de Noether pour les surfaces arithmétiques*, Invent. Math. 98 (1989), 491–498, <https://doi.org/10.1007/BF01393833>, §2.4 and Théorème 2.5, p. 496.
- A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra Number
  Theory 8 (2014), 89–140, <https://doi.org/10.2140/ant.2014.8.89>: §2.2, pp. 95–97, with
  Definition 2.2.1, p. 97 (arithmetic surfaces; semistable and minimal), and Remark 2.2.2, p. 97
  (blowing up a smooth closed point of a semistable minimal model gives a semistable model that is
  no longer minimal); §2.3, pp. 97–98 (the semistable minimal regular model of a curve and the
  invariants $h_{\mathrm{Fal}}$, $e$, $\Delta$ and $\delta_{\mathrm{Fal}}$, each a degree,
  intersection number or sum divided by $[K : \mathbb{Q}]$); Lemma 2.4.7, p. 102 (the Noether
  formula $12 h_{\mathrm{Fal}}(X) = e(X) + \Delta(X) + \delta_{\mathrm{Fal}}(X) - 4g \log(2\pi)$,
  of which the display above is $[K : \mathbb{Q}]$ times).
