# Krueger-Thiemer accumulation and loading-dose theorem for multicompartment regimens

Repeated bolus dosing of a drug with linear multicompartment kinetics converges to a unique periodic steady state given by geometric-series superposition; a single loading dose reaches it at once for one compartment but not when two or more exponential phases are present.

Let a bolus dose $D$ into the central compartment produce the plasma response $C_1(t)=\sum_{i=1}^nA_ie^{-\lambda_it}$, $t\ge0$, with distinct $\lambda_i>0$ and real $A_i\ne0$, and let identical boluses be given at times $0,\tau,2\tau,\dots$ with $\tau>0$, so that after $N$ doses $C_N(t)=\sum_{k=0}^{N-1}C_1(t+k\tau)$ for $t\in[0,\tau)$.

**Theorem (Krueger-Thiemer, 1966).** Under the hypotheses above $C_N\to C_{ss}$ uniformly on $[0,\tau)$ as $N\to\infty$, where

$$
C_{ss}(t)=\sum_{i=1}^n\frac{A_ie^{-\lambda_it}}{1-e^{-\lambda_i\tau}}\qquad(0\le t<\tau).
$$

If $n=1$, the loading dose $D/(1-e^{-\lambda_1\tau})$ followed by maintenance doses $D$ gives $C_{ss}$ from the first interval on; if $n\ge2$, no single bolus into the central compartment followed by maintenance doses $D$ yields $C_{ss}$ exactly from the first interval.

## Depends on

None.

## Proof depends on

- [Post-dose closed form for the periodic trajectory](../../one-compartment-linear-pharmacokinetics/post-dose-amount-closed-form.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Superposition of bolus responses for linear multicompartment kinetics under repeated dosing
2. Geometric series summation and convergence to a unique periodic steady state
3. Loading-dose analysis: exact for one compartment, impossible by a single bolus for two or more exponential phases

## Sources

- [E. Krueger-Thiemer, *Formal theory of drug dosage regimens. I*, J. Theor. Biol. 13 (1966), 212-235](https://doi.org/10.1016/0022-5193(66)90018-X)
