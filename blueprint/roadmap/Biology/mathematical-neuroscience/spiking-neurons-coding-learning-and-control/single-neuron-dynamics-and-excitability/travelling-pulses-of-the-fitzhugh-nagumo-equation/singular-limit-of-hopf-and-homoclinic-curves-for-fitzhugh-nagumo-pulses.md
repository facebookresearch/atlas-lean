# Singular limit of Hopf and homoclinic bifurcation curves for FitzHugh–Nagumo travelling pulses

**Setting.** For the FitzHugh–Nagumo nerve-conduction equation $u_\tau = \delta u_{xx} + f_a(u) - w + p$, $w_\tau = \epsilon(u - \gamma w)$ with $f_a(u) = u(u-a)(1-u)$, travelling waves $u(x + s\tau)$ with speed $s$ solve a three-dimensional fast–slow ODE. With $a = \frac1{10}$, $\delta = 5$, $\gamma = 1$ and the slow time rescaled, it reads

$$\epsilon\dot x_1 = x_2, \qquad \epsilon\dot x_2 = \tfrac15\big(s x_2 - f(x_1) + y - p\big), \qquad \dot y = \tfrac1s(x_1 - y),$$

with $f(x_1) = x_1(x_1 - 1)(\tfrac1{10} - x_1)$. Homoclinic orbits correspond to travelling pulses, and in the $(p, s)$ parameter plane the system has a C-shaped curve of homoclinic bifurcations and a U-shaped curve of Hopf bifurcations of the equilibrium. The critical curve $C_0 = \{x_2 = 0,\ y = c(x_1)\}$, where $c(x_1) = f(x_1) + p$, has fold points at $x_{1,\pm} = \frac{1}{30}\big(11 \pm \sqrt{91}\big)$, i.e. $x_{1,+} \approx 0.6846$, $x_{1,-} \approx 0.0487$.

**Proposition (singular limit, $\epsilon \to 0$).**
1. *Hopf curve.* The U-shaped Hopf curves have vertical asymptotes $p = p_- \approx 0.0510636$ and $p = p_+ \approx 0.558418$ and the horizontal asymptote $\{(p, s): p \in [p_-, p_+],\ s = 0\}$; at $p_\pm$ the equilibrium passes through the fold points.
2. *Fast heteroclinics.* For $s = 0$ the fast subsystem has a double heteroclinic connection at $\bar p = \bar p^* \approx -0.0619259$, and for each $y_0$ one at $p = \bar p^* + y_0$ in the plane $y = y_0$. The full system has a singular double heteroclinic connection for $s = 0$ at $p = p^* \approx -0.246016$.
3. *Homoclinic curve.* The singular homoclinic curve for positive wave speed ends at $(p, s) = (p_-, s^*)$ with $s^* \approx 1.50815$ on the right and at $(p^*, 0)$ on the left.
4. *Canards.* Near the fold point $(x_{1,-}, c(x_{1,-}))$ of the two-slow/one-fast reduction, the maximal canard lies on $p(\epsilon) = p_- + \frac{241}{364}\cdot\frac{10}{\sqrt{91}}\,\epsilon + O(\epsilon^{3/2})$, about $p_- + 0.694\,\epsilon$, with $p_- = x_{1,-} - f(x_{1,-}) \approx 0.0510636$, and the canard cycles born there are stable.

**Conjecture.** With $A = (p^*, 0)$, $B = (p_-, 0)$ and $C = (p_-, s^*)$, the C-shaped homoclinic bifurcation curves converge as $\epsilon \to 0$ to the union of the segments $AB$ and $AC$ (supported by continuation for $\epsilon$ down to $5 \cdot 10^{-5}$).

## Proof sketch

At $\epsilon = 0$ the dynamics splits into a fast subsystem in $(x_1, x_2)$ with $y$ frozen and a slow flow on the critical curve $C_0$. A travelling pulse is approximated by a singular orbit: a fast front from the left to the right branch of $C_0$, slow drift along it, a fast back, and slow return. The fast front and back exist exactly when the cubic nullcline admits heteroclinic connections at the given $s$, which produces the explicit endpoints; the Hopf asymptotes come from the equilibrium crossing the folds, where the slow flow degenerates. Numerical continuation for small $\epsilon$ matches these singular predictions. The canard formula is the generic fold-point expansion for planar slow–fast systems.

## Remarks

The source states the canard expansion with coefficient $\frac58$ (Guckenheimer and Kuehn, arXiv:1201.5901, Section 2, Proposition 3): "$p(\epsilon)=x_{1,-}-c(x_{1,-})+\frac58\epsilon+O(\epsilon^{3/2})$", and in its proof, for the shifted planar system $x_1' = x_1^2\big(\frac{\sqrt{91}}{10} - x_1\big) - \bar y$, $\bar y' = \epsilon(x_1 - \bar y - p)$ (its Eq. (20)): "Now apply Theorem 3.1 in [37] to find that the maximal canard of (20) is given by: $p(\epsilon)=\frac58\epsilon+O(\epsilon^{3/2})$". It then evaluates the expansion at $\epsilon = 0.01$: "the maximal canard is predicted to occur for $p \approx 0.05731$".

Two corrections are made above.
- The coefficient. Theorem 3.1 of Krupa and Szmolyan (the source's [37]) applies to a normal form whose $x_1^2$ coefficient is $1$ at the fold, while in Eq. (20) it is $a = \frac{\sqrt{91}}{10}$; the value $\frac58$ is what the theorem gives for $a = 1$. Rescaling $X = a x_1$, $Y = a\bar y$ gives the normal form $X' = X^2 - X^3/a^2 - Y$, $Y' = \epsilon(X - Y - a p)$, for which the theorem gives $a p = \big(\frac14 + \frac{3}{8a^2}\big)\epsilon + O(\epsilon^{3/2})$, that is $p = \frac{241}{364}\cdot\frac{10}{\sqrt{91}}\,\epsilon + O(\epsilon^{3/2})$. The same rescaling is consistent with the source's exact Hopf curve, its Eq. (19), whose slope at $\epsilon = 0$ is $p_{H,-}'(0) = \frac{1}{2a}$. With the corrected coefficient the predicted maximal canard at $\epsilon = 0.01$ is $p \approx 0.0580$, still after the Hopf point $p_{H,-}(0.01) \approx 0.05632$.
- The constant term. With $c(x_1) = f(x_1) + p$, the source's printed $x_{1,-} - c(x_{1,-})$ would read $p = p_-/2 + \frac{5}{16}\epsilon$. Its proof, a shift of $p$ by $x_{1,-}$ minus the fold height of the cubic without $p$, and its value $0.05731 = p_- + \frac58\cdot 0.01$ give $p_-$, so the page writes $p_- = x_{1,-} - f(x_{1,-})$.

## Sources

- John Guckenheimer and Christian Kuehn, "Homoclinic orbits of the FitzHugh-Nagumo equation: The singular-limit", *Discrete and Continuous Dynamical Systems - S* 2 (2009), 851–872, <https://doi.org/10.3934/dcdss.2009.2.851>. Preprint version: arXiv:1201.5901 (2012), Section 1.2 (travelling-wave system), Section 2 (fold points, Propositions 1–4), Section 3 (Propositions 5–7 and Conjecture 1), <https://doi.org/10.48550/arXiv.1201.5901>.
