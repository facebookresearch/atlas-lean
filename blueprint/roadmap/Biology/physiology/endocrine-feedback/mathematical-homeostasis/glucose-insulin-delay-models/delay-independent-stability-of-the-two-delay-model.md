# Delay-independent stability of the two-delay glucose–insulin model

In the two-delay glucose–insulin model, a single inequality between the linearization coefficients at the steady state keeps the steady state stable for all positive values of both delays.

**Setting.** Consider the [two-delay glucose–insulin model](two-delay-glucose-insulin-model.md) under the condition giving the unique positive steady state $(G^*,I^*)$, and let

$$A=f_2'(G^*)+f_3'(G^*)f_4(I^*)>0,\quad B=f_3(G^*)f_4'(I^*)>0,\quad C=-f_5'(I^*)>0,\quad D=f_1'(G^*)>0 .$$

The linearization at the steady state is $G'=-AG(t)-BI(t)-CI(t-\tau_2)$, $I'=DG(t-\tau_1)-d_iI(t)$, with characteristic equation

$$\Delta(\lambda)=\lambda^2+(A+d_i)\lambda+d_iA+DB\,e^{-\lambda\tau_1}+DC\,e^{-\lambda(\tau_1+\tau_2)}=0 .$$

**Statement.** If $\tau_1>0$, $\tau_2>0$ and

$$H_1=D(B+C)-d_iA\le0,$$

then the steady state $(G^*,I^*)$ is locally asymptotically stable.

## Context

The condition does not involve the delays. The source also studies delay-dependent instability and Hopf bifurcations under additional hypotheses on the coefficients and delays. Those results, and the periods found in its numerical examples, are outside this page; failure of the displayed inequality alone is not asserted to imply a Hopf bifurcation.

## Depends on

- [Two-delay glucose–insulin model](two-delay-glucose-insulin-model.md)

## Proof depends on

- [Two-delay glucose–insulin model](two-delay-glucose-insulin-model.md)

## Expansion

This node still needs prerequisites that have no page: that for a characteristic equation of this form, roots can enter the right half-plane as the delays vary only by crossing the imaginary axis (continuity of roots in the delays), and the linearized stability principle that turns the root location into stability of the steady state of the delay equation. A good expansion adds those pages and keeps the argument below.

Since $\Delta(0)=d_iA+DB+DC>0$, $\lambda=0$ is never a root, so a change of stability requires a root $\lambda=i\omega$, $\omega>0$. Separating real and imaginary parts and adding squares gives $\omega^4+(A^2+d_i^2)\omega^2+d_i^2A^2\le D^2(B+C)^2$, which is impossible for $\omega>0$ when $d_iA\ge D(B+C)$. For $\tau_1=\tau_2=0$ the characteristic polynomial $\lambda^2+(A+d_i)\lambda+d_iA+DB+DC$ has positive coefficients, so both roots have negative real part; hence no root reaches the closed right half-plane for any positive delays.

## Sources

- J. Li and Y. Kuang, "Analysis of a Model of the Glucose‐Insulin Regulatory System with Two Delays", *SIAM Journal on Applied Mathematics* 67(3) (2007) 757–776, <https://doi.org/10.1137/050634001>; published article read in its PDF at <https://math.la.asu.edu/~kuang/paper/twodelay.pdf>: Section 4, the linearization (4.1), the coefficients (4.2), the characteristic equation (4.3) and the case $\tau_1=\tau_2=0$; definition (4.8) of $H_1$; Section 5.1, the inequality from (5.2), Proposition 5.1 and Theorem 5.2. The displays were read in the page images. The source's display (4.1) writes the insulin decay term as $d_iI_1(t)$; this page reads $I_1$ as the insulin deviation $I$, as in the rest of the source.
