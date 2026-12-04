# Aggregation and balanced growth with price-independent generalized linear preferences

Consider households $i \in [0, 1]$, each with $N(t) = e^{nt}$ members, whose instantaneous utility is the indirect utility $V(P_G, P_S, e_i)$ of the
[expenditure system of price-independent generalized linear preferences](expenditure-system-of-pigl-preferences.md). Each household discounts at $\rho > n$ and holds per-capita wealth $a_i$ with
$\dot a_i = (r - n)a_i + wl_i - e_i$. Aggregate expenditure is $E(t) = N(t)\int_0^1e_i(t)\,di$.

The source's production side has:

- consumption technologies $Y_j = e^{g_jt}L_j^\alpha K_j^{1-\alpha}$ for $j = G, S$;
- an investment technology $Y_I = AK_I$ with $A > \delta$.

Firm optimization (the source's Lemma 2, whose proof is in its Supplemental Material and is taken as given here) gives $r = A - \delta$ and

$$P_j(t) = e^{-g_jt}\frac{A}{1-\alpha}\Bigl[\frac{K_G + K_S}{L}\Bigr]^\alpha,\qquad j = G, S .$$

1. *Euler equation* (Lemma 4). At an interior optimum, every household's per-capita expenditure grows at the rate $g_e$ given by
    $(1 - \varepsilon)g_e + \varepsilon g_{P_S} = r - \rho$. In particular, $g_e$ is the same for all households.

2. *Aggregation* (Proposition 1(i)–(ii) and (25)). Let

    $$\phi = \int_0^1\Bigl[\frac{e_i(t)N(t)}{E(t)}\Bigr]^{1-\varepsilon}di .$$

    - $\phi$ is constant in $t$.
    - The aggregate goods share is $\eta_G = P_GX_G/E = \nu[P_SN/E]^\varepsilon[P_G/P_S]^\gamma\phi$.
    - A household with $e_i = (E/N)\phi^{-1/\varepsilon}$ has the aggregate expenditure shares.
    - Aggregate expenditure grows at $g_E$ with $(1 - \varepsilon)(g_E - n) + \varepsilon g_{P_S} = r - \rho$.

3. *Growth rates on a balanced path* (Proposition 2, under its conditions). Suppose $E$ and $K_G + K_S$ grow at a common constant rate $g^*_E$. Then:

    $$g^*_E - n = \frac{A - \delta - \rho + \varepsilon g_S}{1 - (1-\alpha)\varepsilon},\qquad g^*_{P_j} = -g_j + \alpha(g^*_E - n),\qquad g^*_{P_G} - g^*_{P_S} = g_S - g_G,$$

    and the goods share changes at the constant rate

    $$g^*_{\eta_G} = -\gamma(g_G - g_S) - \varepsilon\bigl[g_S + (1-\alpha)(g^*_E - n)\bigr].$$

    Moreover, $g^*_{\eta_G} \le 0$ if and only if the source's condition

    $$\gamma(g_S - g_G) - \varepsilon\frac{g_S + (1-\alpha)(A - \delta - \rho)}{1 - (1-\alpha)\varepsilon} \le 0$$

    holds.

*Proof.*

*Part 1.* The current-value Hamiltonian $V + \lambda_i[(r - n)a_i + wl_i - e_i]$, with discount rate $\rho - n$, gives $V_e = e_i^{\varepsilon-1}P_S^{-\varepsilon} = \lambda_i$ and $\dot\lambda_i = \lambda_i(\rho - r)$.
Taking logarithmic derivatives of the first condition gives $(\varepsilon - 1)g_{e_i} - \varepsilon g_{P_S} = \rho - r$.

*Part 2.*

- *$\phi$ is constant.* By part 1, all $e_i$ grow at the same rate, so each ratio $e_iN/E = e_i/\int_0^1e_j\,dj$ is constant in $t$, and hence so is $\phi$.
- *Aggregate goods share.* Aggregating $P_Gx^i_G = \nu e_i^{1-\varepsilon}P_S^\varepsilon(P_G/P_S)^\gamma$ over households and members gives

    $$P_GX_G = \nu P_S^\varepsilon(P_G/P_S)^\gamma N\int_0^1e_i^{1-\varepsilon}di .$$

    Dividing by $E$ gives the formula.

- *Representative household.* Its share $\nu[P_S/e_i]^\varepsilon[P_G/P_S]^\gamma$ equals $\eta_G$ exactly when $e_i^{-\varepsilon} = (N/E)^\varepsilon\phi$.
- *Aggregate Euler equation.* Since all $e_i$ grow at $g_e$, $g_E = n + g_e$, and part 1 gives the aggregate equation.

*Part 3.*

- *Prices.* Taking logarithmic derivatives of the price formula, with $L = N$ and $K_G + K_S$ growing at $g^*_E$, gives $g^*_{P_j} = -g_j + \alpha(g^*_E - n)$, and hence the relative price rate.
- *Expenditure growth.* Substituting $g^*_{P_S}$ and $r = A - \delta$ into part 2 gives

    $$(g^*_E - n)[1 - \varepsilon + \alpha\varepsilon] = A - \delta - \rho + \varepsilon g_S .$$

- *Goods share.* From part 2 with $\phi$ constant,

    $$g_{\eta_G} = \varepsilon(g_{P_S} - g_E + n) + \gamma(g_{P_G} - g_{P_S}) .$$

    Substituting the price rates gives the stated formula.

- *Sign condition.* Substituting $g^*_E - n$ gives

    $$g_S + (1-\alpha)(g^*_E - n) = \frac{g_S + (1-\alpha)(A - \delta - \rho)}{1 - (1-\alpha)\varepsilon},$$

    and the equivalence follows. $\square$

The source's Proposition 2 also asserts that, under its conditions (28)–(31), there exists a unique dynamic competitive equilibrium path, on which these
constant growth rates hold together with the sectoral allocation rates (36); that statement is on [existence and uniqueness of the equilibrium path with price-independent generalized linear preferences](existence-and-uniqueness-of-the-equilibrium-path-with-pigl-preferences.md).
Section 4, the quantification, is not stated. The proofs above are this page's own.

## Depends on

- [Expenditure system of price-independent generalized linear preferences](expenditure-system-of-pigl-preferences.md)

## Proof depends on

None.

## Sources

- T. Boppart, "Structural change and the Kaldor facts in a growth model with relative price effects and non-Gorman preferences", *Econometrica* 82(6):2167–2196, 2014, <https://doi.org/10.3982/ECTA11354>, Section 3, equations (4) and (7)–(8), Lemmas 2 and 4, Proposition 1, and Proposition 2 with equations (28)–(37) (printed pp.2176–2184).
