# Tzafriri's validity parameter and the Padé approximant of the total QSSA

Tzafriri's parameter, whose smallness is a sufficient condition for the uniform validity of the total quasi-steady-state approximation, is bounded by a constant that does not depend on the enzyme or substrate concentrations.

**Setting.** Consider the [total-substrate Michaelis–Menten system](total-substrate-michaelis-menten-system.md) with $k_1, k_2 > 0$, $k_{-1} \ge 0$ and $K_M = (k_{-1} + k_2)/k_1 > 0$, total enzyme $e_0 > 0$ and total substrate $s_T = s(0) + c(0) > 0$. Following Ciliberto et al., define the **Padé approximant** of the total QSSA complex concentration (Eq. (5)), so named by Borghans, de Boer and Segel, and **Tzafriri's parameter**

$$c_{\mathrm{Pad\acute{e}}}(\bar{s}) = \frac{e_0 \bar{s}}{K_M + e_0 + \bar{s}}, \qquad \varepsilon(e_0, s_T) = \frac{k_2}{2 k_1 s_T}\left(\frac{1}{\sqrt{1 - r}} - 1\right), \quad r = \frac{4 e_0 s_T}{(K_M + e_0 + s_T)^2}.$$

Tzafriri derived $\varepsilon(e_0, s_T) \ll 1$ as a sufficient condition for the uniform validity of the tQSSA (Ciliberto et al., Eq. (3)).

**Theorem (Tzafriri, as stated by Ciliberto et al., Eq. (4)).** For all $e_0, s_T > 0$,

$$\varepsilon(e_0, s_T) \le \varepsilon(K_M, 0) = \frac{1}{4}\left(1 + \frac{k_{-1}}{k_2}\right)^{-1},$$

where $\varepsilon(K_M, 0)$ is the limit of $\varepsilon(K_M, s_T)$ as $s_T \to 0^+$.

## Depends on

- [Total-substrate reformulation of Michaelis–Menten kinetics](total-substrate-michaelis-menten-system.md)

## Proof depends on

None.

## Sources

- C. Ciliberto, F. Capuani and J. J. Tyson, "Modeling networks of coupled enzymatic reactions using the total quasi-steady state approximation", *PLoS Computational Biology* 3(3) (2007), e45, section "The Total QSSA for Enzyme-Catalyzed Reactions", Eqs. (3)–(5). <https://doi.org/10.1371/journal.pcbi.0030045>
