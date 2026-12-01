# Characteristic equation for tubular transport coupled to delayed vascular feedback

Consider a system that couples a scalar transport equation on $[0, L]$ to two ordinary differential equations through a
delayed signal from the end $x = L$. The functions $F^{(0)}, \dots, F^{(3)}$ are differentiable:

$$\begin{aligned}
\partial_t C(x, t) &= F^{(0)}(D(t))\, \partial_x C(x, t) + F^{(1)}(C(x, t), x), \\
\frac{dD}{dt} &= F^{(2)}(D(t), A(t)), \\
\frac{dA}{dt} &= F^{(3)}\bigl(D(t), A(t), C(L, t - \tau)\bigr),
\end{aligned}$$

with $C(0, t)$ held at a fixed value and delay $\tau \ge 0$. Let $(\bar C(x), \bar D, \bar A)$ be a time-independent solution
with $\bar C \in C^1([0, L])$ and $F^{(0)}(\bar D) \ne 0$, such that $y \mapsto F^{(1)}_C(\bar C(y), y)$ is continuous on
$[0, L]$. Write $F^{(i)}_C, F^{(i)}_D, F^{(i)}_A$ for partial derivatives at that solution, with
$F^{(1)}_C$ evaluated at $(\bar C(y), y)$. Linearize the system about it and look for separable modes
$(C, D, A) - (\bar C, \bar D, \bar A) = (f(x), b_1, b_2)\, e^{\lambda t}$, so that $f(0) = 0$. Suppose

$$\Delta(\lambda) = \bigl(\lambda - F^{(2)}_D\bigr)\bigl(F^{(3)}_A - \lambda\bigr) + F^{(2)}_A F^{(3)}_D \ne 0 .$$

Then a mode with $f(L) \ne 0$ requires $\lambda$ to satisfy

$$1 = \mathcal{K}(\lambda) \int_0^L \bar C'(z)\, e^{\lambda (L - z)/F^{(0)}(\bar D)}
\exp\Bigl(-\int_z^L \frac{F^{(1)}_C(\bar C(y), y)}{F^{(0)}(\bar D)}\, dy\Bigr)\, dz,
\qquad
\mathcal{K}(\lambda) = e^{-\lambda\tau}\, \frac{F^{(0)}_D}{F^{(0)}}\, \frac{F^{(2)}_A F^{(3)}_C}{\Delta(\lambda)} .$$

This is a necessary condition for such modes. It is not an equivalence characterizing the whole spectrum of the linearized
operator, and it says nothing about $\lambda$ with $\Delta(\lambda) = 0$. When $\Delta(\lambda) \ne 0$, every nontrivial mode has
$f(L) \ne 0$ (derived). If $f(L) = 0$, the two vascular rows force $b_1 = b_2 = 0$, since their determinant is
$-\Delta(\lambda)$. The transport row then gives a linear equation for $f$ with $f(0) = 0$, so $f \equiv 0$. The
[combined myogenic and tubuloglomerular-feedback model](combined-myogenic-and-tgf-model-of-afferent-arteriole-control.md)
has this form.

## Depends on

None.

## Proof depends on

## Context

This page was checked clause by clause on 2026-12-01 against the original JATS of the NIH author manuscript. It uses
display equations (3.1)–(3.11), read as MathML trees, and the Section 3 text. The integrating-factor solution (3.9) and
the expression (3.7) for $b_1$ were re-derived from (3.6) and (3.8).

The derivation solves the two vascular rows of the linear system for $b_1$ in terms of $f(L)e^{-\lambda\tau}$. It then
solves the first-order equation for $f$ from $f(0) = 0$ by an integrating factor and evaluates it at $x = L$. In the source
the dependence of $F^{(1)}$ on $x$, through the interstitial concentration $C_e(x)$, is left implicit in the notation.

## Sources

- A. N. Ford Versypt, E. Makrides, J. C. Arciero, L. Ellwein and A. T. Layton, "Bifurcation study of blood flow control in
  the kidney", *Mathematical Biosciences* 263, 169–179 (2015), <https://doi.org/10.1016/j.mbs.2015.02.015>; author
  manuscript in PubMed Central PMC4768488 (NIHMS761729), original JATS XML retrieved through NCBI E-utilities efetch (logged HTTP 200, matching byte count) (187,674 bytes, sha256 2ff723d271804d01b769cddc0690c574047695615c44a93f05f284328e458a3e): Section 3,
  Eqs. (3.1)–(3.11).
