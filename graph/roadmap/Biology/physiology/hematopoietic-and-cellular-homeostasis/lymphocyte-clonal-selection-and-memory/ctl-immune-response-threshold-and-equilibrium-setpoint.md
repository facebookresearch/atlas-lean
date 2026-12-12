# CTL immune response threshold and equilibrium setpoint clamping

In the Nowak–Bangham model with $R_0 > 1$, a positive CTL-controlled equilibrium exists if and only if the immune reproduction threshold exceeds one, at which point infected-cell load is clamped solely by CTL parameters and neither infected-cell nor viral load depends on viral infectivity $\beta$.

**Theorem (Nowak–Bangham CTL threshold and setpoint).** Consider the [Nowak–Bangham CTL viral-control model](nowak-bangham-ctl-viral-control-model.md) with positive parameters $\lambda, d_T, \beta, d_I, k, c, p, c_Z, b > 0$, basic viral reproduction number $R_0 = \lambda \beta k / (d_T d_I c) > 1$, and CTL-free infected equilibrium $I_1^* = \frac{\lambda}{d_I}(1 - 1/R_0) > 0$. Define the **CTL immune reproduction number**

$$R_{\mathrm{CTL}} := \frac{c_Z}{b}\,I_1^* = \frac{c_Z \lambda}{b d_I}\Bigl(1 - \frac{1}{R_0}\Bigr).$$

**1. (Existence and uniqueness of the CTL-controlled equilibrium.)** An equilibrium $E_2^* = (T_2^*, I_2^*, V_2^*, Z_2^*)$ with all four coordinates strictly positive exists if and only if $R_{\mathrm{CTL}} > 1$, and when it exists it is unique:

$$I_2^* = \frac{b}{c_Z}, \qquad V_2^* = \frac{k b}{c c_Z}, \qquad T_2^* = \frac{\lambda c c_Z}{d_T c c_Z + \beta k b}, \qquad Z_2^* = \frac{1}{p}\Bigl(\frac{\beta k T_2^*}{c} - d_I\Bigr).$$

**2. (Setpoint clamping.)** At $E_2^*$, infected-cell abundance $I_2^* = b / c_Z$ depends solely on CTL responsiveness and death rate (independent of $\lambda, d_T, \beta, k, c, p$), free viral load $V_2^* = k b / (c c_Z)$ is independent of $\beta$ and $p$, and equilibrium CTL abundance $Z_2^*$ strictly increases with viral infectivity $\beta$ and decreases with CTL killing efficiency $p$.

**Proof sketch.** Setting $\dot{Z} = (c_Z I - b) Z = 0$ with $Z > 0$ forces $I_2^* = b / c_Z > 0$. Then $\dot{V} = 0$ yields $V_2^* = (k/c) I_2^* = k b / (c c_Z) > 0$, and $\dot{T} = 0$ yields $T_2^* = \lambda / (d_T + \beta V_2^*)$, which simplifies to the stated expression in (1). Finally, $\dot{I} = 0$ with $I_2^* > 0$ gives $p Z_2^* = \beta k T_2^* / c - d_I$. Simplifying $\beta k T_2^* / c > d_I$ yields

$$\frac{\lambda \beta k c_Z}{d_T c c_Z + \beta k b} > d_I \iff c_Z(\lambda \beta k - d_T d_I c) > d_I \beta k b \iff \frac{c_Z \lambda}{b d_I}\Bigl(1 - \frac{1}{R_0}\Bigr) > 1,$$

which is exactly $R_{\mathrm{CTL}} > 1$. Differentiating $Z_2^*$ with respect to $\beta$ gives

$$\frac{\partial Z_2^*}{\partial \beta} = \frac{\lambda d_T c c_Z^2 k}{p\,(d_T c c_Z + \beta k b)^2} > 0,$$

proving (2).

## Depends on

- [Nowak–Bangham CTL viral-control model](nowak-bangham-ctl-viral-control-model.md)
- [Basic viral dynamics model and its within-host basic reproductive number](../../../epidemiology/treatment-resistance-and-immune-escape/within-host-viral-dynamics/basic-viral-dynamics-model-and-its-reproductive-number.md)

## Proof depends on

- [Nowak–Bangham CTL viral-control model](nowak-bangham-ctl-viral-control-model.md)

## Sources

- M. A. Nowak and C. R. M. Bangham, "Population dynamics of immune responses to persistent viruses", *Science* 272(5258) (1996), 74–79 (CTL-controlled equilibrium and responsiveness clamping), <https://doi.org/10.1126/science.272.5258.74>.
- M. A. Nowak and R. M. May, *Virus Dynamics: Mathematical Principles of Immunology and Virology*, Oxford University Press (2000), Chapter 6, <https://www.worldcat.org/oclc/44693622>.
