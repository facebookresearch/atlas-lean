# Mitchell-Schaeffer two-current model restitution formula

In the two-current Mitchell-Schaeffer model, asymptotic analysis gives the explicit restitution curve $\mathrm{APD}=\tau_{\mathrm{close}}\ln\bigl[(1-(1-h_{\min})e^{-\mathrm{DI}/\tau_{\mathrm{open}}})/h_{\min}\bigr]$ with $h_{\min}=4\tau_{\mathrm{in}}/\tau_{\mathrm{out}}$.

Let the normalized membrane voltage $v\in[0,1]$ and gate $h\in[0,1]$ obey $\dot v=h v^2(1-v)/\tau_{\mathrm{in}}-v/\tau_{\mathrm{out}}+J(t)$, with $\dot h=(1-h)/\tau_{\mathrm{open}}$ if $v<v_{\mathrm{gate}}$ and $\dot h=-h/\tau_{\mathrm{close}}$ if $v\ge v_{\mathrm{gate}}$, where all time constants are positive and $\tau_{\mathrm{in}}\ll\tau_{\mathrm{out}}\ll\min(\tau_{\mathrm{open}},\tau_{\mathrm{close}})$. Put $h_{\min}=4\tau_{\mathrm{in}}/\tau_{\mathrm{out}}<1$.

**Theorem (Mitchell and Schaeffer, 2003).** Under the hypotheses above, to leading order in the time-scale ratios, an action potential elicited after a diastolic interval $\mathrm{DI}>0$ beginning from $h=h_{\min}$ has duration

$$
\mathrm{APD}(\mathrm{DI})=\tau_{\mathrm{close}}\ln\frac{1-(1-h_{\min})e^{-\mathrm{DI}/\tau_{\mathrm{open}}}}{h_{\min}},
$$

defined and positive exactly when the gate has recovered above $h_{\min}$; under periodic pacing with $B=\mathrm{APD}+\mathrm{DI}$ the 1:1 response loses stability to alternans when $\mathrm{APD}'(\mathrm{DI})>1$.

## Depends on

None.

## Proof depends on

- [Action-potential-duration restitution stability criterion](../monodomain-and-reentrant-conduction/action-potential-duration-restitution-stability.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Two-current Mitchell-Schaeffer membrane model with a single gating variable
2. Fast-slow analysis in the small time-constant ratios: gate recovery during diastole and gate decay during the action potential
3. Closed-form restitution curve, the refractory threshold and the resulting condition for alternans

## Sources

- [C. C. Mitchell and D. G. Schaeffer, *A two-current model for the dynamics of cardiac membrane*, Bull. Math. Biol. 65 (2003), 767-793](https://doi.org/10.1016/S0092-8240(03)00041-7)
