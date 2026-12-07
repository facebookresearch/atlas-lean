# Linear response of the Butler–Volmer current and the charge-transfer resistance

Near equilibrium the Butler–Volmer current is linear in the overpotential, $j=\eta/R_{\mathrm{ct}}+O(\eta^2)$ with area-specific charge-transfer resistance $R_{\mathrm{ct}}=RT/(nFj_0(\alpha_a+\alpha_c))$.

For the [Butler–Volmer current density](butler-volmer-equation.md) with $j_0,\alpha_a,\alpha_c>0$, $n\ge1$, $T>0$,

$$j'(0)=j_0nf(\alpha_a+\alpha_c)=\frac1{R_{\mathrm{ct}}},\qquad R_{\mathrm{ct}}=\frac{RT}{nFj_0(\alpha_a+\alpha_c)}>0\quad(\Omega\,\mathrm{m}^2),$$

so that $j(\eta)=\eta/R_{\mathrm{ct}}+O(\eta^2)$ as $\eta\to0$.

For a single-step reaction ($\alpha_a+\alpha_c=1$), $R_{\mathrm{ct}}=RT/(nFj_0)$.

## Context

Undergraduate electrochemistry. $R_{\mathrm{ct}}$ is the resistance read from the high-frequency arc of impedance spectra and the small-signal element of equivalent-circuit battery models.

## Expansion

$j$ is smooth with $j'(\eta)=j_0nf(\alpha_ae^{\alpha_anf\eta}+\alpha_ce^{-\alpha_cnf\eta})$ and $j''(\eta)=j_0(nf)^2(\alpha_a^2e^{\alpha_anf\eta}-\alpha_c^2e^{-\alpha_cnf\eta})$. Taylor's theorem with the Lagrange remainder at order one gives $j(\eta)-j'(0)\eta=\tfrac12j''(\eta')\eta^2$ for some $\eta'$ between $0$ and $\eta$. An auxiliary explicit form of the $O(\eta^2)$ term, not stated by the sources: for $|\eta|\le\eta_0$, $|j''(\eta')|\le j_0(nf)^2(\alpha_a^2e^{\alpha_anf\eta_0}+\alpha_c^2e^{\alpha_cnf\eta_0})$, so $|j(\eta)-\eta/R_{\mathrm{ct}}|\le\tfrac12j_0(nf)^2(\alpha_a^2e^{\alpha_anf\eta_0}+\alpha_c^2e^{\alpha_cnf\eta_0})\eta^2$. Lecture 13, Sec. 3A, displays the expansion $I=I_0\big(\frac{ne\eta}{k_BT}+\frac{1-2\alpha}{2}\big(\frac{ne\eta}{k_BT}\big)^2+\dots\big)$ and $R_{\mathrm{act}}=k_BT/(neI_0)$ for complementary coefficients $\alpha_a=1-\alpha$, $\alpha_c=\alpha$; the slope for independent coefficients is the derivative of the law at $\eta=0$.

Statement prerequisites:

- [Butler–Volmer equation](butler-volmer-equation.md)

Proof prerequisites:

- [Taylor's theorem with the Lagrange remainder](../../../Analysis/real-functions/differential-calculus/taylor-theorem-with-lagrange-remainder.md)

## Sources

- M. Z. Bazant, *10.626 Electrochemical Energy Systems*, MIT OpenCourseWare, Spring 2014, lecture notes, Lecture 13: Butler-Volmer equation, Sec. 3A (linearized expansion of $I$ for $|\eta|\ll k_BT/ne$, $I\sim I_0ne\eta/k_BT$ and the constant resistance $R_{\mathrm{act}}=k_BT/(neI_0)$ of the Faradaic reaction). [Lecture PDF](https://old.ocw.mit.edu/courses/chemical-engineering/10-626-electrochemical-energy-systems-spring-2014/lecture-notes/MIT10_626S14_S11lec13.pdf); [course](https://ocw.mit.edu/courses/10-626-electrochemical-energy-systems-spring-2014/)
