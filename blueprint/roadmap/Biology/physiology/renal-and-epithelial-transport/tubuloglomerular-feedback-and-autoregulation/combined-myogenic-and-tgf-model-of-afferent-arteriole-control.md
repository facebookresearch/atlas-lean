# Combined myogenic and tubuloglomerular-feedback model of afferent-arteriole control

A model of renal blood-flow control that couples chloride transport along the thick ascending limb (TAL) of a short-loop
nephron with the wall mechanics of its afferent arteriole. Position $x \in [0, L]$ runs along the TAL from the loop bend
to the macula densa. The unknowns are the TAL chloride concentration $C(x, t)$, the arteriolar diameter $D(t)$ and the
smooth-muscle activation $A(t)$:

$$\begin{aligned}
\partial_t C(x, t) &= -\frac{1}{\pi r^2} F(D(t))\, \partial_x C(x, t) - \frac{2}{r}\left(\frac{V_{\max} C(x, t)}{K_m + C(x, t)} + p\,\bigl(C(x, t) - C_e(x)\bigr)\right), \\
\frac{dD}{dt} &= \frac{1}{t_d}\, \frac{2}{P_{avg,c}} \left(\frac{P_{avg}\, D(t)}{2} - T_{total}(D(t), A(t))\right), \\
\frac{dA}{dt} &= \frac{1}{t_a}\Bigl(A_{total}\bigl(C(L, t - \tau), D(t)\bigr) - A(t)\Bigr),
\end{aligned}$$

with $C(0, t) = C_0$ and feedback delay $\tau$. The TAL is water-impermeable, with radius $r$. Its flow is the fraction
$\alpha\beta$ of the Poiseuille flow through the arteriole:

$$F(D) = \alpha\beta\, \frac{\pi D^4 \Delta P}{128 \mu l},$$

where $\Delta P$ is the pressure drop along an arteriolar segment of length $l$, $\mu$ is the viscosity, $\beta$ the fraction
of arteriolar flow filtered and $\alpha$ the fraction of that filtrate reaching the TAL. The interstitial concentration is
$C_e(x) = C_0\bigl(B e^{-2x/L} + 1 - B\bigr)$ with $B = (1 - C_e(L)/C_0)/(1 - e^{-2})$.

The wall tension is passive plus activated,

$$T_{total}(D, A) = c_{pass}\, e^{c_{pass,1}(D/D_0 - 1)} + A\, c_{act}\, e^{-((D/D_0 - c_{act,1})/c_{act,2})^2},$$

and the steady activation is a sigmoid of a stimulus combining the myogenic response with TGF:

$$A_{total}(C_L, D) = \frac{1}{1 + e^{-S_{tone}(C_L, D)}}, \qquad
S_{tone}(C_L, D) = c_{myo}\, \frac{P_{avg} D}{2} + \frac{c_2}{1 + e^{-c_{TGF}(C_L - C_{MD})}} - c_{tone}.$$

$P_{avg}$ is the arteriolar midpoint pressure and $P_{avg,c}$ its control value; $t_d$, $t_a$, $D_0$ and the $c$-constants are
model parameters.

**Domain (page restrictions).** The page also assumes:
- $r, \mu, l, L > 0$;
- $t_d, t_a, D_0, P_{avg,c} > 0$ and $c_{act,2} \ne 0$;
- $K_m > 0$, $C \ge 0$ and $D > 0$.

The interstitial profile requires $C_0 > 0$.

## Depends on

- [Pump power and the Poiseuille pipe law](../../../../Physics/fluid-mechanics/pipe-flow-networks/pump-power-and-the-poiseuille-pipe-law.md), for the arteriolar flow
- [Michaelis–Menten rate law](../../../systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate.md), for the saturable transport rate

## Proof depends on

## Context

This page was checked clause by clause on 2026-12-01 against the original JATS of the NIH author manuscript. It uses
display equations (2.1)–(2.11), read as MathML trees, and the Section 2 text: the water-impermeable TAL, the boundary
condition $C(0, t) = C_0$ at the loop bend, the meanings of $\alpha$, $\beta$, $\Delta P$, $l$ and $\mu$, and the
midpoint pressures. The source's characteristic-equation analysis (Section 3) and its bifurcation results are not
stated here.

## Sources

- A. N. Ford Versypt, E. Makrides, J. C. Arciero, L. Ellwein and A. T. Layton, "Bifurcation study of blood flow control in
  the kidney", *Mathematical Biosciences* 263, 169–179 (2015), <https://doi.org/10.1016/j.mbs.2015.02.015>; author
  manuscript in PubMed Central PMC4768488 (NIHMS761729), original JATS XML retrieved through NCBI E-utilities efetch (logged HTTP 200, matching byte count) (187,674 bytes, sha256 2ff723d271804d01b769cddc0690c574047695615c44a93f05f284328e458a3e): Section 2,
  Eqs. (2.1)–(2.11).
