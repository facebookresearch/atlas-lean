# Constant-field boundary-value and Bernoulli-factor lemma

On a slab $[0, a]$, the constant-coefficient linear boundary-value problem $c'(x) - (w/a) c(x) = -J/D$ with prescribed endpoint values $c(0) = c_0$ and $c(a) = c_a$ determines $J$ uniquely via the positive continuous Bernoulli factor $\psi(w) = w / (e^w - 1)$ (extended by $\psi(0) = 1$), which obeys the reflection identity $\psi(-w) = e^w \psi(w)$.

**Setting.** Define $\psi : \mathbb{R} \to \mathbb{R}$ by

$$
\psi(w) = \begin{cases} \dfrac{w}{e^w - 1}, & w \neq 0, \\[6pt] 1, & w = 0. \end{cases}
$$

Fix $a > 0$, $D > 0$, $w \in \mathbb{R}$, and real endpoint values $c_0, c_a \in \mathbb{R}$.

**Lemma.**

1. *Positivity, continuity, and reflection identity.* The function $\psi$ is continuous on $\mathbb{R}$, satisfies $\psi(w) > 0$ for every $w \in \mathbb{R}$, and obeys

    $$
    \psi(-w) = e^w\,\psi(w) \qquad (w \in \mathbb{R}).
    $$

    In particular, for all $w, c_0, c_a \in \mathbb{R}$,

    $$
    -\psi(-w)\big(c_0 e^{-w} - c_a\big) = \psi(w)\big(c_a e^w - c_0\big).
    $$

2. *Boundary-value flux identity.* If $c : [0, a] \to \mathbb{R}$ is continuously differentiable on $[0, a]$ and solves

    $$
    c'(x) - \frac{w}{a}\,c(x) = -\frac{J}{D} \qquad (x \in [0, a]), \qquad c(0) = c_0, \quad c(a) = c_a,
    $$

    for a constant $J \in \mathbb{R}$, then $J$ is uniquely determined by

    $$
    J = \frac{D}{a}\,\psi(w)\big(c_0 e^w - c_a\big).
    $$

    Conversely, for this value of $J$, there exists a unique $c \in C^1([0, a])$ solving the ODE and boundary conditions.

## Depends on

None.

## Proof depends on

None.

## Proof sketch

For $w > 0$, $e^w > 1$ so $w/(e^w - 1) > 0$; for $w < 0$, $e^w < 1$ so both numerator and denominator are negative and $w/(e^w - 1) > 0$; at $w = 0$, $\lim_{w \to 0} (e^w - 1)/w = 1$ gives continuity and $\psi(0) = 1 > 0$. For $w \neq 0$, multiplying numerator and denominator of $\psi(-w) = -w / (e^{-w} - 1)$ by $-e^w$ gives $w e^w / (e^w - 1) = e^w \psi(w)$, which also holds at $w = 0$; substituting $\psi(-w) = e^w \psi(w)$ yields the anion-reversal identity, proving part 1. For part 2, multiplying the ODE by the integrating factor $e^{-w x / a}$ gives $\frac{d}{dx}\big(c(x) e^{-w x / a}\big) = -(J/D) e^{-w x / a}$ on $[0, a]$. Integrating from $0$ to $a$: when $w = 0$, $c_a - c_0 = -(J/D)a$, so $J = (D/a)(c_0 - c_a)$; when $w \neq 0$, $c_a e^{-w} - c_0 = -(J a / (D w))(1 - e^{-w})$, and multiplying by $-e^w$ yields $c_0 e^w - c_a = (J a / (D w))(e^w - 1)$, so $J = (D/a)\psi(w)(c_0 e^w - c_a)$. Integrating from $0$ to $x \in [0, a]$ determines $c(x)$ uniquely in terms of $c_0$ and $J$, establishing both existence and uniqueness.

## Sources

- O. Alvarez and R. Latorre, "The enduring legacy of the 'constant-field equation' in membrane ion transport", *Journal of General Physiology* 149(10) (2017), 911–920, <https://doi.org/10.1085/jgp.201711839> (PMC5688357): Appendix A, Eqs. (A2)–(A8) (integrating-factor integration of the constant-field Nernst–Planck ODE on $[0, a]$), and section "The Goldman current equation", Eqs. (13a)–(14) (cation/anion unification).
