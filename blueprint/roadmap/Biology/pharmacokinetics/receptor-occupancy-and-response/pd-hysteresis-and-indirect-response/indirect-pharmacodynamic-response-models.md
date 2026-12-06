# Dayneka–Garg–Jusko indirect pharmacodynamic response models

The four Dayneka–Garg–Jusko indirect-response models describe physiological biomarkers whose drug effect acts by inhibiting or stimulating either the zero-order production rate or the first-order dissipation rate of the response variable.

**Definition.** Let $C : [0, \infty) \to [0, \infty)$ be a continuous plasma drug concentration profile, and fix positive turnover constants $k_{\mathrm{in}} > 0$ (zero-order production) and $k_{\mathrm{out}} > 0$ (first-order loss), giving pre-drug baseline $R_0 = k_{\mathrm{in}} / k_{\mathrm{out}} > 0$. Fix potency parameters $IC_{50}, SC_{50} > 0$, Hill exponent $\gamma > 0$, maximal fractional inhibition $I_{\max} \in (0, 1]$, and maximal fractional stimulation $S_{\max} > 0$, and define the Hill modulation factors

$$I(C) = 1 - \frac{I_{\max}\,C^\gamma}{IC_{50}^\gamma + C^\gamma}, \qquad S(C) = 1 + \frac{S_{\max}\,C^\gamma}{SC_{50}^\gamma + C^\gamma}.$$

Starting from $R(0) = R_0$, the **four Dayneka–Garg–Jusko indirect-response models** for the physiological response $R(t)$ are:

- *Model I (inhibition of production)*: $\dot{R} = k_{\mathrm{in}}\,I(C(t)) - k_{\mathrm{out}}\,R$;
- *Model II (inhibition of loss)*: $\dot{R} = k_{\mathrm{in}} - k_{\mathrm{out}}\,I(C(t))\,R$;
- *Model III (stimulation of production)*: $\dot{R} = k_{\mathrm{in}}\,S(C(t)) - k_{\mathrm{out}}\,R$;
- *Model IV (stimulation of loss)*: $\dot{R} = k_{\mathrm{in}} - k_{\mathrm{out}}\,S(C(t))\,R$.

## Depends on

- [Baseline-plus-increment Hill response](../../pharmacodynamic-response-models/response.md)

## Proof depends on

None.

## Sources

- N. L. Dayneka, V. Garg, and W. J. Jusko, "Comparison of four basic models of indirect pharmacodynamic responses", *Journal of Pharmacokinetics and Biopharmaceutics* 21(4) (1993), 457–478 (indirect-response Models I–IV), <https://doi.org/10.1007/BF01061691>.
