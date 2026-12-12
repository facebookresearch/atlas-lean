# Debye–Hückel limiting law

As the ionic strength tends to zero, the Debye–Hückel mean ionic activity coefficient approaches the limiting law $\ln\gamma_\pm=-A_{\mathrm{DH}}|z_+z_-|\sqrt{I_m}$: the limiting slope of $\ln\gamma_\pm$ against $\sqrt{I_m}$ is $-A_{\mathrm{DH}}|z_+z_-|$, independent of $a$.

Under the hypotheses of the [Debye–Hückel mean ionic activity coefficient](debye-hueckel-mean-ionic-activity-coefficient.md),

$$\lim_{I_m\to0^+}\frac{\ln\gamma_\pm}{\sqrt{I_m}}=-A_{\mathrm{DH}}|z_+z_-| .$$

The **limiting law** $\ln\gamma_\pm\approx-A_{\mathrm{DH}}|z_+z_-|\sqrt{I_m}$ is therefore exact to first order in
$\sqrt{I_m}$ and does not depend on the ion-size parameter $a$.

## Remarks

**The source's version.** DeVoe obtains "the following expression for the logarithm of the mean ionic activity coefficient of an electrolyte solute: $\ln\gamma_{\pm} = -\frac{A_{\mathrm{DH}}\left|z_{+}z_{-}\right|\sqrt{I_m}}{1+B_{\mathrm{DH}}a\sqrt{I_m}}$" (Eq. 10.4.7), and continues: "As the molalities of all solutes become small, Eq. 10.4.7 becomes $\ln\gamma_{\pm} = -A_{\mathrm{DH}}\left|z_{+}z_{-}\right|\sqrt{I_m}$ (infinite dilution). This form is known as the Debye–Hückel limiting law. Note that the limiting law contains no adjustable parameters." (Eq. 10.4.8). Both passages are in Section 10.4; the second is quoted from the second edition, version 10 (2020), p. 298, since the LibreTexts copy cited below gives Eq. 10.4.7 but not that passage.

## Context

Graduate physical chemistry; measured $\ln\gamma_\pm$ of HCl and CaCl$_2$ approach the predicted limiting slopes, while the full equation fits a wider range. This is the dilute-electrolyte correction used to extrapolate standard cell potentials to infinite dilution.

## Depends on

- [Debye–Hückel mean ionic activity coefficient](debye-hueckel-mean-ionic-activity-coefficient.md)

## Proof depends on

None.

## Expansion

Write $A=A_{\mathrm{DH}}|z_+z_-|$, $B=B_{\mathrm{DH}}$ and $s=\sqrt{I_m}\ge0$, with $A_{\mathrm{DH}},B_{\mathrm{DH}},a$ fixed. Then $\ln\gamma_\pm=-As/(1+Bas)$ and $-As/(1+Bas)+As=ABas^2/(1+Bas)\in[0,ABas^2]$. Dividing by $s>0$ and letting $s\to0^+$ gives the limit. The explicit constant $A_{\mathrm{DH}}B_{\mathrm{DH}}a|z_+z_-|$ in the bound is this algebra on DeVoe's Eq. 10.4.7; DeVoe names the limiting law (Eq. 10.4.8) and says that the measured curves of Fig. 10.4 have its limiting slopes.

Derived here, not stated in the source: for every $I_m\ge0$, the same computation gives

$$0\le\ln\gamma_\pm+A_{\mathrm{DH}}|z_+z_-|\sqrt{I_m}=\frac{A_{\mathrm{DH}}B_{\mathrm{DH}}\,a\,|z_+z_-|\,I_m}{1+B_{\mathrm{DH}}a\sqrt{I_m}}\le A_{\mathrm{DH}}B_{\mathrm{DH}}\,a\,|z_+z_-|\,I_m ,$$

so $\ln\gamma_\pm=-A_{\mathrm{DH}}|z_+z_-|\sqrt{I_m}+O(I_m)$ as $I_m\to0^+$.

## Sources

- H. DeVoe, *Thermodynamics and Chemistry*, 2nd edition, Chemistry LibreTexts edition, Section 10.4, Eq. 10.4.7 and the paragraph on Fig. 10.4, which names the Debye–Hückel limiting law (Eq. 10.4.8) and says the measured curves have the limiting slopes it predicts; this edition cites Eq. 10.4.8 and Fig. 10.4 but displays neither. [Section 10.4](https://chem.libretexts.org/Bookshelves/Physical_and_Theoretical_Chemistry_Textbook_Maps/DeVoes_Thermodynamics_and_Chemistry/10%3A_Electrolyte_Solutions/10.04%3A_The_Debye-Huckel_Theory)
- H. DeVoe, *Thermodynamics and Chemistry*, 2nd edition, version 10 (2020), the author's PDF, Section 10.4, Eqs. 10.4.7–10.4.8, pp. 297–298. [Thermodynamics and Chemistry](https://web.archive.org/web/20260916100007/https://www2.chem.umd.edu/thermobook/v10-screen.pdf)
