# Laing-Troy-Gutkin-Ermentrout multiple bumps in working-memory neural fields

For the Amari neural field with an oscillatory decaying kernel and a smooth firing rate, stationary solutions are equivalent to homoclinic orbits of a fourth-order ODE, and multi-bump states exist and coexist stably over a range of thresholds.

Let $u_t = -u + \int_{\mathbb{R}} w(x - y)\, f\big(u(y,t)\big)\, dy$ with the kernel $w(x) = e^{-b|x|}\big(b \sin|x| + \cos x\big)$, $b > 0$, whose Fourier transform is a rational function, and a smooth increasing sigmoid firing rate $f$ with threshold $h$ and gain $r > 0$.

**Theorem (Laing, Troy, Gutkin and Ermentrout, 2002).** Under the hypotheses above, stationary solutions $u(x)$ are exactly the solutions of the fourth-order ODE

$$
u'''' - 2(b^2 - 1) u'' + (b^2 + 1)^2 u = 4b(b^2 + 1)\, f(u) ,
$$

that are bounded on $\mathbb{R}$; localized N-bump states correspond to homoclinic orbits to the rest state, and for $f$ close to a Heaviside function the authors construct N-bump homoclinics for several $N$ and show that single and multiple bumps coexist and are stable over an interval of thresholds $h$, modelling working memory with multiple items.

## Depends on

None.

## Proof depends on

- [Amari's stability criterion for bump widths](../../amari-neural-field-bump-solutions/width-stability.md)
- [Picard–Lindelöf theorem with an explicit existence interval](../../../../Analysis/ordinary-differential-equations/picard-iteration/picard-lindelof-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Fourier transform of the kernel and the equivalence with a fourth-order ODE.
2. Shooting and homoclinic-orbit construction of N-bump solutions.
3. Stability of multi-bump states and their coexistence over a range of thresholds.

## Sources

- [C. R. Laing, W. C. Troy, B. Gutkin and G. B. Ermentrout, *Multiple bumps in a neuronal model of working memory*, SIAM J. Appl. Math. 63 (2002), 62-97](https://doi.org/10.1137/S0036139901389495)
