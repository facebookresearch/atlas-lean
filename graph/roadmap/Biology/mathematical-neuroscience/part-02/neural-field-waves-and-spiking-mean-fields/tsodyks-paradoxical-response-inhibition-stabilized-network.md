# Tsodyks-Skaggs-Sejnowski-McNaughton paradoxical response of inhibition-stabilized networks

In a two-population excitatory-inhibitory rate model at a linearly stable fixed point, the steady inhibitory rate has a negative derivative with respect to the inhibitory drive exactly when the frozen excitatory eigenvalue is positive, i.e. the excitatory subnetwork with inhibition frozen is linearly unstable: the signature of inhibition stabilization.

Let $\tau_E \dot E = -E + f_E(w_{EE} E - w_{EI} I + h_E)$, $\tau_I \dot I = -I + f_I(w_{IE} E - w_{II} I + h_I)$ with $\tau_E, \tau_I > 0$, weights $w_{EE}, w_{EI}, w_{IE} > 0$, $w_{II} \ge 0$, and $f_E, f_I$ continuously differentiable. Let $(E^*, I^*)$ be a fixed point at the input $h_I$ at which $a = f_E'(w_{EE}E^* - w_{EI}I^* + h_E) > 0$ and $b = f_I'(w_{IE}E^* - w_{II}I^* + h_I) > 0$, and assume it is linearly stable.

**Theorem (Tsodyks, Skaggs, Sejnowski and McNaughton, 1997).** Under the hypotheses above, $D = (1 - a w_{EE})(1 + b w_{II}) + a b\, w_{EI} w_{IE} > 0$, the fixed point depends continuously differentiably on $h_I$ near the given value, and

$$
\frac{dI^*}{dh_I} = \frac{b\,(1 - a w_{EE})}{D}, \qquad \frac{dE^*}{dh_I} = -\frac{a b\, w_{EI}}{D} < 0 .
$$

Hence $dI^*/dh_I < 0$ (a paradoxical decrease of inhibition when the inhibitory population is driven harder) if and only if $a w_{EE} > 1$, that is, if and only if the excitatory subnetwork with inhibition held fixed, $\tau_E \dot E = -E + f_E(w_{EE}E - w_{EI}I^* + h_E)$, is linearly unstable at $E^*$ (its linearization has the positive eigenvalue $(a w_{EE} - 1)/\tau_E$): the network is inhibition-stabilized in the linear sense. At $a w_{EE} = 1$ the response $dI^*/dh_I$ vanishes and the frozen linearization has a zero eigenvalue, so nonlinear stability of the frozen subnetwork is undetermined there. The derivative formulas use $\tau_E \tau_I \det J = D$ for the Jacobian $J$ of the full system, so linear stability gives $D > 0$, and the implicit function theorem; compare Eqs. (9)-(10) and Fig. 4 of Tsodyks et al.

## Depends on

None.

## Proof depends on

- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)
- [Routh–Hurwitz: a real 2 × 2 matrix is Hurwitz iff tr M < 0 < det M](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-hurwitz-iff-trace-neg-and-det-pos.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Fixed points of the two-population rate model, the Jacobian and the identity tau_E tau_I det J = D.
2. Implicit differentiation of the fixed-point equations with respect to the inhibitory drive.
3. Sign of the local derivative dI*/dh_I and its equivalence with a positive eigenvalue of the frozen excitatory subnetwork (linear inhibition stabilization); the critical slope a w_EE = 1.

## Sources

- [M. V. Tsodyks, W. E. Skaggs, T. J. Sejnowski and B. L. McNaughton, *Paradoxical effects of external modulation of inhibitory interneurons*, J. Neurosci. 17 (1997), 4382-4388](https://doi.org/10.1523/JNEUROSCI.17-11-04382.1997)
