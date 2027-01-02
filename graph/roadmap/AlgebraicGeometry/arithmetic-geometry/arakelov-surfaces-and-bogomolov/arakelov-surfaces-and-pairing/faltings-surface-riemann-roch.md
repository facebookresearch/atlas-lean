# Faltings's arithmetic Riemann–Roch theorem for surfaces

The target is a formula for the change in the Faltings arithmetic Euler characteristic
when the trivial line bundle is replaced by an admissible Hermitian line bundle.

Let $K$ be a number field with ring of integers $\mathcal O_K$, and let
$\pi \colon \mathcal X \to \operatorname{Spec}\mathcal O_K$ be a regular arithmetic surface
whose generic fibre has genus $g \ge 1$. Write $\overline{\omega}$ for the relative dualizing
sheaf $\omega_{\mathcal X/\mathcal O_K}$ with its Arakelov metrics and
$\overline{\mathcal O}_{\mathcal X}$ for the trivial line with the unit metric.
Write $\chi_{\mathrm{Falt}}$ for the [Faltings arithmetic Euler characteristic](faltings-arithmetic-euler-characteristic.md).
In terms of the Arakelov intersection pairing, the identity to establish for every
Arakelov admissible Hermitian line bundle $\overline{\mathcal L}$ on $\mathcal X$ is

$$
\chi_{\mathrm{Falt}}(\overline{\mathcal L}) =
\frac{1}{2}\bigl(\overline{\mathcal L}\cdot
  (\overline{\mathcal L}\otimes\overline{\omega}^{-1})\bigr)_{\mathrm{Ar}} +
\chi_{\mathrm{Falt}}(\overline{\mathcal O}_{\mathcal X}).
$$

For the separate question of the Hodge degree on a semistable minimal regular model, see
[the arithmetic Noether formula](../../../algebraic-curves/arakelov-invariants-of-curves/noether-formula-proof/arithmetic-noether-formula.md).
The [comparison of the Faltings and Quillen metrics](faltings-quillen-comparison.md)
concerns the relation with the Quillen version of arithmetic Riemann–Roch.

## Expansion

Check the hypotheses and normalizations of the displayed target against the cited statements,
in particular the range of regular models, the metrics on the dualizing and trivial lines,
and the common degree convention for both sides. Separate the computation of the change
under a divisor twist from the reduction of an arbitrary admissible line bundle to such
steps. Keep the value at the trivial line as the constant of the formula.

## Depends on

- [Regular arithmetic surface](regular-arithmetic-surface.md)
- [Admissible Hermitian line bundles](admissible-hermitian-line-bundle-on-arithmetic-surface.md)
- [The Faltings arithmetic Euler characteristic](faltings-arithmetic-euler-characteristic.md)
- [Invariance of the Arakelov pairing under linear equivalence](invariance-of-arakelov-pairing-under-linear-equivalence.md), for the pairing on line bundles
- [Arakelov–Faltings arithmetic adjunction formula](faltings-adjunction-formula.md), for the metric on the relative dualizing sheaf

## Proof depends on

- [Divisor induction in arithmetic Riemann–Roch](divisor-induction-in-arithmetic-riemann-roch.md), for the change under twisting
- [Arakelov–Faltings arithmetic adjunction formula](faltings-adjunction-formula.md), for the intersection calculation in the divisor step

## Sources

- Gerd Faltings, *Calculus on arithmetic surfaces*, Annals of Mathematics (2) 119 (1984), no. 2,
  387–424, <https://doi.org/10.2307/2007043>, Theorems 1 and 3 (not read; unverified).
- Serge Lang, *Introduction to Arakelov Theory*, Springer, 1988,
  <https://doi.org/10.1007/978-1-4612-1031-3>, Chapter V, §2, Theorem 2.1 (not read; unverified).
