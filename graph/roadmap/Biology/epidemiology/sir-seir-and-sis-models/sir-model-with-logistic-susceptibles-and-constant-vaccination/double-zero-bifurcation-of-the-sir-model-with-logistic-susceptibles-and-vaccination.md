# Double-zero bifurcation of the SIR model with logistic susceptibles and constant vaccination

**Model.** Let $A, \beta, m, \mu, d, g > 0$ (carrying capacity of susceptibles, transmission rate, birth rate, natural death rate, disease-induced death rate, recovery rate), put $\sigma = \mu + d$ and $\mathcal{R}_0 = A\beta/(\sigma+g)$. The bifurcation parameters are $r > 0$ and $p \ge 0$, the proportion of newborns successfully vaccinated; $r$ keeps $A, \beta, m$ fixed and sets the removal rate to $c_r = A\beta/r$, so that $c_r = \sigma + g$ at $r = \mathcal{R}_0$. The reduced system is

$$\dot S = S(A - S) - \beta I S - p m, \qquad \dot I = \beta I S - c_r I,$$

on $(S, I) \in [0,\infty)^2$, extended by $\dot S = 0$, $\dot I = -c_r I$ on the line $S = 0$; at $(r, p) = (\mathcal{R}_0, 0)$ its field, Jacobian and endemic equilibrium are those of the model without vaccination. A trajectory is a continuous map $x : [0,\infty) \to [0,\infty)^2$ that satisfies the integral equation of the extended field. Write

$$p_{SN} = \frac{A^2}{4m},\quad p_T(r) = \frac{A^2}{m}\frac{r-1}{r^2},\quad p_H(r) = \frac{A^2}{m r^2},\quad p_B(r) = \frac{\big(-2\beta + 1 + 2\sqrt{\beta(r+\beta-2)}\big)A^2}{m r^2},$$

$E_0^p = \big(\tfrac{A - \sqrt{A^2-4pm}}{2}, 0\big)$, $E_1^p = \big(\tfrac{A + \sqrt{A^2-4pm}}{2}, 0\big)$, $E_2 = \big(\tfrac{c_r}{\beta}, \tfrac{-pm\beta^2 + A c_r \beta - c_r^2}{\beta^2 c_r}\big)$, and $J$ for the Jacobian of the field at $E_2$ (at the given $r$ and $p$).

**Theorem (double-zero bifurcation diagram).** For all such $A, \beta, m, \mu, d, g$:

1. For every $r > 0$ and $p \ge 0$ the extended field has a unique semiflow of trajectories on $[0,\infty)^2$, and the region $\{(S, I) \in [0,\infty)^2 : S \le A,\ S + I \le A(c_r + A)/c_r\}$ is positively invariant under it.
2. For every $r > 0$ and $p \ge 0$, the zeros of the field are exactly $E_2$ and, when $p \le p_{SN}$, $E_0^p$ and $E_1^p$; $E_2$ lies in the open quadrant exactly when $r > 1$ and $p < p_T(r)$; and the zeros of the extended field in $[0,\infty)^2$ are $(0, 0)$ and the zeros of the field with $S > 0$.
3. At $(r, p) = (2, p_{SN})$, $E_2 = (A/2, 0)$ and $J$ is a nonzero nilpotent matrix with characteristic polynomial $X^2$.
4. At $r = 2$: for $0 \le p < p_{SN}$, $E_0^p \ne E_1^p$ and both are zeros of the field; at $p = p_{SN}$ both equal $(A/2, 0)$; and at $(S, I, p) = (A/2, 0, p_{SN})$ the $\dot S$-component has derivative $-m$ in $p$ and second derivative $-2$ in $S$. For every $r > 0$ and $p > p_{SN}$ there is no zero $(S, 0)$ with $S > 0$.
5. At $(r, p) = (1, 0)$, $E_2 = E_1^0$; for $p = 0$ and $r$ slightly below $1$, $E_2$ is a saddle and $E_1^0$ a stable node, and for $r$ slightly above $1$, $E_2$ is a stable node and $E_1^0$ a saddle. For $1 < r < 2$, $E_2 = E_1^p$ at $p = p_T(r)$; for $p$ slightly below $p_T(r)$, $E_2$ is a stable node and $E_1^p$ a saddle, and slightly above, $E_2$ is a saddle and $E_1^p$ a stable node. For $r > 2$, $E_2 = E_0^p$ at $p = p_T(r)$; for $p$ slightly below $p_T(r)$, $E_2$ is an unstable node and $E_0^p$ a saddle, and slightly above, $E_2$ is a saddle and $E_0^p$ an unstable node.
6. For $r > 0$ with $\beta(r + \beta - 2) > 0$, the discriminant $(\operatorname{tr} J)^2 - 4\det J$ vanishes at $p = p_B(r)$; for $p$ slightly below $p_B(r)$ it is negative and the eigenvalues of $J$ are non-real, and slightly above it is positive and they are real.
7. For every $r_0 > 2$, with $p = p_H(r_0)$ fixed: at $r = r_0$, $\operatorname{tr} J = 0 < \det J$, and $\operatorname{tr} J$ has derivative $2A/r_0^2$ in $r$ and $m r_0/A$ in $p$; for $r$ slightly below $r_0$, $E_2$ is a stable focus and the field has a nonconstant periodic orbit in the open quadrant along which the integral of the trace of the Jacobian over one period is positive, and these orbits lie within any given distance of $E_2$ once $r$ is close enough to $r_0$; for $r$ slightly above $r_0$, $E_2$ is an unstable focus.
8. For every $r > 0$, at $p = p_H(r)$, $\operatorname{tr} J = 0$ and $\det J = c_r^2(r-2)/\beta$; for $1 < r < 2$ the $I$-coordinate of $E_2$ is then negative and $E_2$ is a saddle.
9. $p_T(r) < p_{SN}$ for $r > 1$, $r \ne 2$; $p_T(2) = p_H(2) = p_B(2) = p_{SN}$; and $p_H(r) < p_T(r) < p_{SN}$ for $r > 2$.
10. There is a nonempty open set of parameters $(r, p)$ with $r > 2$ and $0 < p < p_H(r)$ at which the initial states in the invariant region whose $I$-coordinate stays eventually above some positive constant form a measurable set of positive Lebesgue measure; and there is such a nonempty open set at which, moreover, the basin of $E_2$ is a bounded, open, connected subset of the invariant region containing $E_2$ whose boundary is a nonconstant periodic orbit in the open quadrant along which the integral of the trace of the Jacobian over one period is positive.
11. For $0 < r < 1$ and every $p \ge 0$, $I(t) \to 0$ from every initial state in $[0,\infty)^2$.

The source does not prove the well-posedness in item 1, the derivative values in items 4 and 7, the types of $E_2$ outside the open quadrant in items 5 and 8, the node classifications where it says sink or source, the positive integral in items 7 and 10 (it says unstable periodic solution), the determinant value in item 8, the basin identification in item 10, or item 11.

## Remarks

The source's claims beyond the statement above.

- "In the regions F, G and H, the high vaccination does not play a major role in the elimination of the disease because the carrying capacity $A$ is small compared with the number of *Infected* individuals that are being generated." (Section 4.3)
- "F and G: The equilibrium $E_{2}^{p}$ is unstable and all initial conditions are in a region conducive to the disappearance of the disease." and "H: No endemic equilibria exist. The equilibria $E_{0}^{p}$ and $E_{1}^{p}$ repel Lebesgue almost all trajectories towards the origin." (Section 7, simulations of Figure 5 with $A = 1.1$, $\beta = 1.3$, $m = \sigma = g = 0.35$)

## Sources

- J. P. S. Maurício de Carvalho and A. A. Rodrigues, "SIR model with vaccination: bifurcation analysis", arXiv:2211.16339 (2022): model in Section 3, Lemma 1 (invariant region), Theorem A (main result, Section 4), Lemma 3 (ordering of the bifurcation curves), Lemma 8 (subcritical Hopf bifurcation, Section 6), Sections 4.2 and 6.6 and Figure 5 (numerical location of the heteroclinic cycle), Sections 4.3 and 7 (high-vaccination regions). <https://doi.org/10.48550/arXiv.2211.16339>. Published version: Qualitative Theory of Dynamical Systems 22(3) (2023), article 105, <https://doi.org/10.1007/s12346-023-00802-2>; locators above refer to the arXiv version.
