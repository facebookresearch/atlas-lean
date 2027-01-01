# Asymptotics of the modified Bessel kernel

For $\nu \in \mathbb R$ and $w \in \mathbb C$ with $\operatorname{Re} w > 0$, define the modified Bessel function of the second kind by

$$K_\nu(w) = \int_0^\infty e^{-w \cosh s} \cosh(\nu s)\, ds.$$

Then, with the principal branches of powers and of the [logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md):

1. $K_\nu(w) = K_{-\nu}(w)$;
2. as $|w| \to 0$ with $\operatorname{Re} w > 0$, $K_\nu(w) = \frac{\Gamma(|\nu|)}{2}(w / 2)^{-|\nu|}(1 + o(1))$ for $\nu \ne 0$, where $\Gamma$ is the [Euler gamma function](../../../special-functions/gamma-function/euler-gamma-function/measurable-gamma.md), and $K_0(w) = -\log w\,(1 + o(1))$;
3. as $|w| \to \infty$ with $\operatorname{Re} w > 0$, $K_\nu(w) = \sqrt{\pi / (2w)}\, e^{-w}(1 + O(|w|^{-1}))$;
4. for $\nu = \pm \tfrac{1}{2}$, $K_{\pm 1/2}(w) = \sqrt{\pi / (2w)}\, e^{-w}$.

## Depends on

- [Euler gamma function](../../../special-functions/gamma-function/euler-gamma-function/measurable-gamma.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md)

## Proof depends on

None.

## Sources

- F. W. J. Olver, D. W. Lozier, R. F. Boisvert, and C. W. Clark, *NIST Digital Library of Mathematical Functions*, Release 1.2.9, 2026-12-15, <https://dlmf.nist.gov/>: §10.27, Equation 10.27.3; §10.30, Equations 10.30.2 and 10.30.3; §10.32, Equation 10.32.9; §10.39, Equation 10.39.2; §10.40, Equation 10.40.2.
