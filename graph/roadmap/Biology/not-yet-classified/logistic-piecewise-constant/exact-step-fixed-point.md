# Fixed point and multiplier of the exact one-step map

Let $A > 0$ and $b > 0$, and let
$f = E_{A,b}$ (`exactStep`), $f(x) = \frac{A x}{b x + (A - b x) e^{-A}}$, the one-step map of a
density whose frozen growth term $A$ does not depend on it. Then $x^* = A/b$ is a positive fixed
point of $f$ with $f'(x^*) = e^{-A}$ and $e^{-A} \in (0, 1)$, and $x^*$ is locally asymptotically
stable: for every $\varepsilon > 0$ there is $\delta > 0$ such that $|f^k(x_0) - x^*| < \varepsilon$
for every $k \in \mathbb N$ whenever $|x_0 - x^*| < \delta$, and there is $\delta > 0$ such that
$f^k(x_0) \to x^*$ as $k \to \infty$ whenever $|x_0 - x^*| < \delta$.

## Sources

- F. Bozkurt, A. Yousef, D. Baleanu and J. Alzabut, "A mathematical model of the evolution and spread of pathogenic coronaviruses from natural host to human host", Chaos, Solitons & Fractals 138 (2020), 109931, Section 3, Eq. (6), the diagonal entries $e^{-\bar\psi_1}$, $e^{-\bar\psi_3}$ and $e^{-\bar\psi_5}$ of the Jacobian at the positive equilibrium, for components whose frozen term does not involve their own density. The fixed point, the multiplier and the local asymptotic stability of the scalar map are derived here.
