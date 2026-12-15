# The classes $\alpha_M$ and $\beta_M$ are nef

Let $M$ be a loopless matroid with [Bergman fan](bergman-fan.md) $\Sigma_M$. Then

1. the class [$\alpha_M$](alpha-class.md) is the class of a convex piecewise linear function on
   $\Sigma_M$, and
2. the class [$\beta_M$](beta-class.md) is the class of a convex piecewise linear function on
   $\Sigma_M$.

In other words, $\alpha_M$ and $\beta_M$ are [nef](nef-and-ample-classes.md).

The source proves each part by showing that, for a given cone $\sigma_{\emptyset < \mathcal{F}}$ of
$\Sigma_M$, spanned by the vectors $e_F$ of a flag $\mathcal{F}$ of nonempty proper flats, the class
is represented by a nonnegative piecewise linear function that vanishes on that cone: for
$\alpha_M$ the representative $\alpha_{M,i}$ for an element $i$ in none of the flats of
$\mathcal{F}$, and for $\beta_M$ the representative $\beta_{M,i}$ for an element $i$ of
$\min \mathcal{F}$ (the intersection of the flats of $\mathcal{F}$, which is $E$ for the empty
flag).

## Depends on

- [Nef and ample classes in the Chow ring of a matroid](nef-and-ample-classes.md), for convex
  piecewise linear functions and nef classes
- [The class $\alpha_M$](alpha-class.md), for $\alpha_M$
- [The class $\beta_M$](beta-class.md), for $\beta_M$
- [Bergman fan of a matroid](bergman-fan.md), for the fan $\Sigma_M$

## Proof depends on

- [The class $\alpha_M$ does not depend on the element](alpha-class-eq.md), for the representative
  $\alpha_{M,i}$ chosen for each cone
- [The class $\beta_M$ does not depend on the element](beta-class-eq.md), for the representative
  $\beta_{M,i}$ chosen for each cone

## Sources

- K. Adiprasito, J. Huh and E. Katz, *Hodge theory for combinatorial geometries*, Ann. of Math. 188
  (2018), 381–452, read in arXiv:1511.02888v2, <https://arxiv.org/abs/1511.02888>: Section 9.2,
  Lemma 9.7 and its proof, p. 59, with Sections 2.2 and 3.2, pp. 6 and 9 ($\min \mathcal{F}$). The
  arXiv version was read; it was not confirmed against the published text.
