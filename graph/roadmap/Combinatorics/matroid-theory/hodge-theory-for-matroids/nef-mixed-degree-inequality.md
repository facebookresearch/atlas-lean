# A mixed degree inequality for a nef class

Let $M$ be a loopless matroid of rank $r + 1$, and let $\deg$ be its
[degree map](is-degree-map.md) on the [Chow ring](chow-ring.md) $A^*(M)_\mathbb{R}$. Let $\ell_1$
and $\ell_2$ be elements of the [graded piece](graded-piece.md) $A^1(M)_\mathbb{R}$. If $\ell_2$ is
[nef](nef-and-ample-classes.md), then

$$\deg(\ell_1 \, \ell_1 \, \ell_2^{\,r-2}) \, \deg(\ell_2 \, \ell_2 \, \ell_2^{\,r-2}) \le \deg(\ell_1 \, \ell_2 \, \ell_2^{\,r-2})^2 .$$

The source proves it first for an ample $\ell_2$: the
[hard Lefschetz theorem and Hodge–Riemann relations for every ample class](hl-and-hr-for-ample-classes.md)
make the decomposition $A^1(M)_\mathbb{R} = \langle \ell_2 \rangle \oplus P^1_{\ell_2}$ orthogonal
for the form $(a_1, a_2) \mapsto -\deg(a_1 \ell_2^{r-2} a_2)$, negative definite on
$\langle \ell_2 \rangle$ and positive definite on $P^1_{\ell_2}$, so that its restriction to the
span of $\ell_1$ and $\ell_2$ is indefinite unless $\ell_1$ is a multiple of $\ell_2$. For a nef
$\ell_2$ it chooses an ample class $\ell$, which exists because the ample cone of the Bergman fan of
$M$ is nonempty (the discussion after Proposition 4.4, p. 15), uses that $\ell_2$ is nef to deduce
that $\ell_2 + t \ell$ is ample for every $t > 0$, and lets $t$ tend to $0$.

## Depends on

- [Nef and ample classes in the Chow ring of a matroid](nef-and-ample-classes.md), for nef classes
- [The Chow ring $A^*(M)_\mathbb{R}$ of a matroid](chow-ring.md), for the ring
- [Graded piece $A^q(M)_\mathbb{R}$ of the Chow ring](graded-piece.md), for $A^1(M)_\mathbb{R}$
- [Degree map of a matroid of rank $r + 1$](is-degree-map.md), for $\deg$

## Proof depends on

- [Hard Lefschetz theorem and Hodge–Riemann relations for every ample class](hl-and-hr-for-ample-classes.md),
  for $\mathrm{HL}(\ell_2)$ and $\mathrm{HR}(\ell_2)$ in degree one when $\ell_2$ is ample, and for
  the ample classes $\ell_2 + t\ell$
- [Nef and ample classes in the Chow ring of a matroid](nef-and-ample-classes.md), for the ample
  and nef cones

## Sources

- K. Adiprasito, J. Huh and E. Katz, *Hodge theory for combinatorial geometries*, Ann. of Math. 188
  (2018), 381–452, read in arXiv:1511.02888v2, <https://arxiv.org/abs/1511.02888>: Section 9.1,
  p. 56 (the setting, a loopless matroid of rank $r + 1$), Section 9.2,
  Lemma 9.6 and its proof, pp. 58–59, which uses Theorem 8.8 for $P = P_M$ and the discussion after
  Proposition 4.4, p. 15. The arXiv version was read; it was not confirmed against the published
  text.
