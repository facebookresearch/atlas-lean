# Factored total current for potassium, sodium, and chloride

Let $V\in\mathbb R$ be the inside-minus-outside voltage across a membrane at absolute temperature $T>0$. Let $R>0$ be the gas constant and $F>0$ the Faraday constant. For each $i\in\{\mathrm K,\mathrm{Na},\mathrm{Cl}\}$, let $P_i\ge 0$ be its voltage-independent permeability and let $c_{i,\mathrm{in}},c_{i,\mathrm{out}}\ge 0$ be its bulk concentrations on the two sides. The valences of potassium and sodium are $+1$, and that of chloride is $-1$. Let $I_i(V)$ be its outward current density, given by the Goldman–Hodgkin–Katz current law with its continuous value at zero voltage if $P_i>0$, and by zero if $P_i=0$. Set

$$
\begin{aligned}
A&=P_{\mathrm K}c_{\mathrm K,\mathrm{out}}+P_{\mathrm{Na}}c_{\mathrm{Na},\mathrm{out}}+P_{\mathrm{Cl}}c_{\mathrm{Cl},\mathrm{in}},\\
B&=P_{\mathrm K}c_{\mathrm K,\mathrm{in}}+P_{\mathrm{Na}}c_{\mathrm{Na},\mathrm{in}}+P_{\mathrm{Cl}}c_{\mathrm{Cl},\mathrm{out}}.
\end{aligned}
$$

Write $w=FV/(RT)$ and let $\psi(w)=w/(e^w-1)$ for $w\ne 0$, with $\psi(0)=1$. Then for every real $V$,

$$
I_{\mathrm K}(V)+I_{\mathrm{Na}}(V)+I_{\mathrm{Cl}}(V)=F\psi(w)(Be^w-A).
$$

This formula uses the same outward-current convention at zero voltage.

## Depends on

- [Goldman–Hodgkin–Katz current equation](goldman-hodgkin-katz-current-equation.md)
- [Constant-field boundary-value and Bernoulli-factor lemma](constant-field-boundary-value-and-bernoulli-factor-lemma.md)

## Proof depends on

None.

## Sources

- O. Alvarez and R. Latorre, "The enduring legacy of the ‘constant-field equation’ in membrane ion transport", Journal of General Physiology 149(10), 911–920 (2017), doi:10.1085/jgp.201711839, Introduction, Eq. (1), and section "The Goldman current equation", Eqs. (13a)–(14).
