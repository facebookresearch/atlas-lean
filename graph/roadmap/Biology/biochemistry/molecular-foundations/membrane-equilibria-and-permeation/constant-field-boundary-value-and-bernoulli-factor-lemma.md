# Constant-field boundary-value and Bernoulli-factor lemma

On a slab `$[0, a]$`, the constant-coefficient linear boundary-value problem `$c'(x) - (w/a) c(x) = -J/D$` with prescribed endpoint values `$c(0) = c_0$` and `$c(a) = c_a$` determines `$J$` uniquely via the positive continuous Bernoulli factor `$\psi(w) = w / (e^w - 1)$` (extended by `$\psi(0) = 1$`), which obeys the reflection identity `$\psi(-w) = e^w \psi(w)$`.

**Setting.** Define `$\psi : \mathbb{R} \to \mathbb{R}$` by

$$
\psi(w) = \begin{cases} \dfrac{w}{e^w - 1}, & w \neq 0, \\[6pt] 1, & w = 0. \end{cases}
$$

Fix `$a > 0$`, `$D > 0$`, `$w \in \mathbb{R}$`, and real endpoint values `$c_0, c_a \in \mathbb{R}$`.

**Lemma.**

1. _Positivity, continuity, and reflection identity._ The function `$\psi$` is continuous on `$\mathbb{R}$`, satisfies `$\psi(w) > 0$` for every `$w \in \mathbb{R}$`, and obeys

$$
\psi(-w) = e^w\,\psi(w) \qquad (w \in \mathbb{R}).
$$

In particular, for all `$w, c_0, c_a \in \mathbb{R}$`,

$$
-\psi(-w)\big(c_0 e^{-w} - c_a\big) = \psi(w)\big(c_a e^w - c_0\big).
$$

2. _Boundary-value flux identity._ If `$c : \mathbb{R} \to \mathbb{R}$` is continuously differentiable on `$[0, a]$` and solves

$$
c'(x) - \frac{w}{a}\,c(x) = -\frac{J}{D} \qquad (x \in [0, a]), \qquad c(0) = c_0, \quad c(a) = c_a,
$$

where `$c'(x)$` is the derivative within `$[0, a]$`, including at both endpoints, for a constant `$J \in \mathbb{R}$`, then `$J$` is uniquely determined by

$$
J = \frac{D}{a}\,\psi(w)\big(c_0 e^w - c_a\big).
$$

Conversely, for this value of `$J$`, there exists a `$c : \mathbb{R} \to \mathbb{R}$` continuously differentiable on `$[0, a]$` solving the ODE with within-slab derivatives and boundary conditions, and its restriction to `$[0, a]$` is unique.

## Sources

- O. Alvarez and R. Latorre, "The enduring legacy of the 'constant-field equation' in membrane ion transport", *Journal of General Physiology* 149(10) (2017), 911–920, <https://doi.org/10.1085/jgp.201711839> (PMC5688357): Appendix A, Eqs. (A2)–(A8) (integrating-factor integration of the constant-field Nernst–Planck ODE on $[0, a]$), and section "The Goldman current equation", Eqs. (13a)–(14) (cation/anion unification).
