# Free-enzyme parametrization of phosphorylation steady states

Let $n\ge 1$ be an integer. In the sequential distributive phosphorylation cycle, a kinase $E$ adds one phosphate and a phosphatase $F$ removes one. For $0\le i<n$ the mass-action reactions are

$$S_i+E\rightleftharpoons ES_i\to S_{i+1}+E,\qquad S_{i+1}+F\rightleftharpoons FS_{i+1}\to S_i+F.$$

Here $S_i$ is the substrate with $i$ phosphates. Fix positive real rate constants $\kappa_1,\ldots,\kappa_{6n}$. At step $i$ take $\kappa_{6i+1},\kappa_{6i+2},\kappa_{6i+3}$ for binding, unbinding and catalysis by $E$, respectively, and $\kappa_{6i+4},\kappa_{6i+5},\kappa_{6i+6}$ in that order for $F$. Put $T_{-1}=1$ and, for $0\le i<n$, set

$$K_i=\frac{\kappa_{6i+1}}{\kappa_{6i+2}+\kappa_{6i+3}},\qquad L_i=\frac{\kappa_{6i+4}}{\kappa_{6i+5}+\kappa_{6i+6}},\qquad T_i=T_{i-1}\frac{\kappa_{6i+3}K_i}{\kappa_{6i+6}L_i}.$$

**Parametrization.** The set of strictly positive concentration vectors at which the mass-action field vanishes is exactly the image of the following map. Choose the free concentrations $e=[E]$, $f=[F]$ and $s_0=[S_0]$ arbitrarily in $\mathbb R_{>0}$. Retain those three coordinates and fill in the others, for $0\le i<n$, by

$$\begin{aligned}
[S_{i+1}] &= T_i e^{i+1} f^{-(i+1)}s_0,\\
{}[ES_i] &= K_i T_{i-1} e^{i+1} f^{-i}s_0,\\
{}[FS_{i+1}] &= L_i T_i e^{i+1} f^{-i}s_0.
\end{aligned}$$

No conserved totals are fixed in this image equality.

## Depends on

- [Futile cycle states](../chemical-reaction-network-theory/multisite-phosphorylation/futile-cycle-steady-states/state.md)
- [Reaction rates](../chemical-reaction-network-theory/multisite-phosphorylation/futile-cycle-steady-states/rates.md)
- [Positivity of every concentration](../chemical-reaction-network-theory/multisite-phosphorylation/futile-cycle-steady-states/is-positive.md)
- [Vanishing of the mass-action field](../chemical-reaction-network-theory/multisite-phosphorylation/futile-cycle-steady-states/is-steady.md)

## Proof depends on

- [Substrate equations](../chemical-reaction-network-theory/multisite-phosphorylation/futile-cycle-steady-states/ds.md)
- [Kinase complex equations](../chemical-reaction-network-theory/multisite-phosphorylation/futile-cycle-steady-states/dc.md)
- [Phosphatase complex equations](../chemical-reaction-network-theory/multisite-phosphorylation/futile-cycle-steady-states/dd.md)
- [Free kinase equation](../chemical-reaction-network-theory/multisite-phosphorylation/futile-cycle-steady-states/de.md)
- [Free phosphatase equation](../chemical-reaction-network-theory/multisite-phosphorylation/futile-cycle-steady-states/df.md)

## Sources

- E. Feliu, N. Kaihnsa, T. de Wolff and O. Yürük, [Parameter Region for Multistationarity in n-Site Phosphorylation Networks](https://curis.ku.dk/ws/files/374844131/Parameter_Region_for_Multistationarity.pdf), *SIAM Journal on Applied Dynamical Systems* 22(3) (2023), §1, network (2), p. 2025, and §2.1, (5)–(6), the formulas following (7) and the image statement at (8), pp. 2028–2029.
