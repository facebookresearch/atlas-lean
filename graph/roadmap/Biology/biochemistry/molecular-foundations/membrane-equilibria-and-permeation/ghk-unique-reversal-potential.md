# Unique reversal potential for potassium, sodium, and chloride

Let $V\in\mathbb R$ be the inside-minus-outside voltage across a membrane at absolute temperature $T>0$, with gas constant $R>0$ and Faraday constant $F>0$. For $i\in\{\mathrm K,\mathrm{Na},\mathrm{Cl}\}$ let $P_i\ge 0$ be its voltage-independent permeability and $c_{i,\mathrm{in}},c_{i,\mathrm{out}}\ge 0$ its bulk concentrations on the two sides. Use valences $+1,+1,-1$, respectively. Let $I_{\mathrm{tot}}(V)$ be the sum of their outward Goldman–Hodgkin–Katz current densities, using the continuous values at $V=0$ and taking a species with zero permeability to contribute zero. Suppose both sums

$$
\begin{aligned}
A&=P_{\mathrm K}c_{\mathrm K,\mathrm{out}}+P_{\mathrm{Na}}c_{\mathrm{Na},\mathrm{out}}+P_{\mathrm{Cl}}c_{\mathrm{Cl},\mathrm{in}},\\
B&=P_{\mathrm K}c_{\mathrm K,\mathrm{in}}+P_{\mathrm{Na}}c_{\mathrm{Na},\mathrm{in}}+P_{\mathrm{Cl}}c_{\mathrm{Cl},\mathrm{out}}
\end{aligned}
$$

are strictly positive. Then for every $V\in\mathbb R$,

$$
I_{\mathrm{tot}}(V)=0\quad\Longleftrightarrow\quad V=\frac{RT}{F}\ln(A/B),
$$

where $\ln$ is the natural logarithm.

## Depends on

- [Goldman–Hodgkin–Katz current equation](goldman-hodgkin-katz-current-equation.md)

## Proof depends on

- [Factored total current for potassium, sodium, and chloride](ghk-factored-total-current.md)

## Sources

- O. Alvarez and R. Latorre, "The enduring legacy of the ‘constant-field equation’ in membrane ion transport", Journal of General Physiology 149(10), 911–920 (2017), doi:10.1085/jgp.201711839, Introduction, Eq. (2), and section "The Goldman equation for zero-current potential", Eqs. (15)–(16).
