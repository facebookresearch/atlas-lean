# Existence and uniqueness of the equilibrium path with price-independent generalized linear preferences

In the [growth economy with price-independent generalized linear preferences](growth-economy-with-pigl-preferences.md), suppose the parameters satisfy

$$A - \delta - \rho + \varepsilon g_S > 0,\qquad \rho > (1-\alpha)\varepsilon(A - \delta - n) + n + \varepsilon g_S,$$

$$\alpha^\varepsilon\bar l^\varepsilon \ge \frac{1-\varepsilon}{1-\gamma}\nu\Bigl[\frac{L(0)}{K(0)}\,\frac{A(1 - (1-\alpha)\varepsilon)}{\rho - n - \varepsilon g_S - \varepsilon(1-\alpha)(A - \delta - n)}\Bigr]^{\varepsilon(1-\alpha)},$$

and

$$\gamma(g_S - g_G) - \varepsilon\frac{g_S + (1-\alpha)(A - \delta - \rho)}{1 - (1-\alpha)\varepsilon} \le 0 .$$

Then there exists a unique dynamic competitive equilibrium path, and along it:

1. per-capita expenditure, the wage, aggregate capital and the capital used in the consumption sectors grow at constant rates, with

    $$g^*_E - n = g^*_w = \frac{A - \delta - \rho + \varepsilon g_S}{1 - (1-\alpha)\varepsilon} > 0,\qquad g^*_K = g^*_{K_G+K_S} = g^*_E;$$

    the saving rate is constant, the interest rate is $A - \delta$, and the prices change at the constant rates $g^*_{P_j} = -g_j + \alpha(g^*_E - n)$ for $j = G, S$;

2. the goods expenditure share changes at the constant rate

    $$g^*_{\eta_G} = -\gamma(g_G - g_S) - \varepsilon\bigl[g_S + (1-\alpha)(g^*_E - n)\bigr] \le 0,$$

    capital and labor in the goods sector grow at $g^*_{K_G} = g^*_K + g^*_{\eta_G}$ and $g^*_{L_G} = n + g^*_{\eta_G}$, with $g^*_{K_G} \le g^*_K \le g_{K_S}(t)$ and $g^*_{L_G} \le n \le g_{L_S}(t)$ at every $t$, and the
    relative price changes at the constant rate $g^*_{P_G} - g^*_{P_S} = g_S - g_G$.

*Planned proof.* The source argues by the following steps; the proof remains to be written.

1. Firm optimization and goods-market clearing give aggregate expenditure $E = \frac{A}{1-\alpha}(K_G + K_S)$, so $g_E = g_e + n = g_{K_G+K_S}$, and the price rates follow; with $r = A - \delta$, the
    aggregate Euler equation then forces $g_e$ to equal the constant $g^*_E - n$ at every date.
2. With that rate, each household's budget constraint is a linear differential equation; the second parameter condition gives $A - \delta - n - g^*_e > 0$, so the
    transversality condition holds if and only if the homogeneous term vanishes, which makes every household's wealth grow at $g^*_e$ and gives uniqueness.
3. The poorest household holds no wealth and spends $w\bar l$; the third condition is the validity condition for it at date $0$, and the fourth keeps the condition
    valid at later dates, so it holds for every household at every date.
4. The share and allocation rates in part 2 are the growth-rate forms of the share formula and the sectoral production functions.

The interior characterization used in these steps is on [aggregation and balanced growth with price-independent generalized linear preferences](aggregation-and-balanced-growth-with-pigl-preferences.md).

## Depends on

- [Growth economy with price-independent generalized linear preferences](growth-economy-with-pigl-preferences.md)
- [Aggregation and balanced growth with price-independent generalized linear preferences](aggregation-and-balanced-growth-with-pigl-preferences.md)

## Proof depends on

None.

## Sources

- T. Boppart, "Structural change and the Kaldor facts in a growth model with relative price effects and non-Gorman preferences", *Econometrica* 82(6):2167–2196, 2014, <https://doi.org/10.3982/ECTA11354>, Section 3.5.4, Proposition 2 with (28)–(37) (printed pp.2183–2184), and Appendix A (printed pp.2193–2194).
