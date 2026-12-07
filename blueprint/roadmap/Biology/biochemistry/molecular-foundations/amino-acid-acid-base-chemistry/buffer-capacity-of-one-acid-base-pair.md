# Buffer capacity of one acid–base pair

For one acid–base pair of total concentration $C$, the buffer capacity, the amount of strong base per litre needed per unit rise in pH, is $\beta=\ln(10)\,C\,K_a h/(K_a+h)^2$. It is largest at $\mathrm{pH}=pK_a$, where it equals $\ln(10)\,C/4$.

**Setting.** One ionizable group, in the notation of the [Henderson–Hasselbalch equation](henderson-hasselbalch-equation.md): forms HA and $\mathrm A^-$ at equilibrium with ideal activities, total concentration $C=[\mathrm{HA}]+[\mathrm A^-]>0$, acid dissociation constant $K_a>0$, hydrogen-ion concentration $h>0$, $\mathrm{pH}=-\log_{10}h$ and $pK_a=-\log_{10}K_a$. The deprotonated fraction is $\alpha(\mathrm{pH})=1/(1+10^{\,pK_a-\mathrm{pH}})$. A strong base added to the solution is taken up only by converting HA to $\mathrm A^-$, so the base taken up per litre, counted from the fully protonated form, is $B(\mathrm{pH})=C\,\alpha(\mathrm{pH})$; the hydrogen and hydroxide ions of water itself are left out. The *buffer capacity* is the slope of this titration curve,

$$
\beta(\mathrm{pH})=\frac{dB}{d\,\mathrm{pH}}.
$$

**Statement.**

1. $\beta=\ln(10)\,C\,\alpha(1-\alpha)=\ln(10)\,C\,\dfrac{K_a h}{(K_a+h)^2}$.
2. $\beta$ is largest at $\mathrm{pH}=pK_a$, where $[\mathrm{HA}]=[\mathrm A^-]$, and there it equals $\beta_{\max}=\ln(10)\,C/4$.

## Context

Acid–base chemistry and physiology. Item 1 is the equation used in the second source to compute the buffer capacity of each buffering group in blood, written there with the factor $2.3$ for $\ln 10$; that source defines buffer capacity, after Van Slyke, as the derivative of the titration curve. The page covers one pair only. It leaves out the contribution of water, which matters only at very low or very high pH, and says nothing about how the capacities of several buffers in one solution combine.

## Depends on

- [Henderson–Hasselbalch equation](henderson-hasselbalch-equation.md)

## Proof depends on

- [Henderson–Hasselbalch equation](henderson-hasselbalch-equation.md)

## Expansion

*Derivation.* Item 1: by the [Henderson–Hasselbalch equation](henderson-hasselbalch-equation.md), item 2, $\alpha=1/(1+10^{\,pK_a-\mathrm{pH}})$. Differentiating, $d\alpha/d\,\mathrm{pH}=\ln(10)\,10^{\,pK_a-\mathrm{pH}}/(1+10^{\,pK_a-\mathrm{pH}})^2=\ln(10)\,\alpha(1-\alpha)$, so $\beta=C\,d\alpha/d\,\mathrm{pH}=\ln(10)\,C\,\alpha(1-\alpha)$. Since $\alpha=K_a/(K_a+h)$ and $1-\alpha=h/(K_a+h)$, this is $\ln(10)\,C\,K_ah/(K_a+h)^2$. Item 2: with $x=10^{\,\mathrm{pH}-pK_a}>0$, $\alpha=x/(1+x)$ and $\alpha(1-\alpha)=x/(1+x)^2=1/(x+2+1/x)$. Since $x+1/x\ge2$, with equality at $x=1$, $\beta\le\ln(10)\,C/4$, with equality at $\mathrm{pH}=pK_a$; there $\alpha=1/2$, so $[\mathrm{HA}]=[\mathrm A^-]$.

## Sources

- A. Bellelli, "Blood buffers: The viewpoint of a biochemist", *Physiological Reports* 13(9) (2025), e70333, <https://doi.org/10.14814/phy2.70333>; open-access full text read through Europe PMC (PMC12051385), Section 2, "The buffer capacity of blood in vitro" (buffer capacity defined by Van Slyke as the derivative of the titration curve) and the note to Table 1 (the equation $\beta=2.3\times K_a\times C\times[\mathrm{H_3O^+}]/(K_a+[\mathrm{H_3O^+}])^2$).
- P. Flowers, K. Theopold, R. Langley and W. R. Robinson, *Chemistry 2e*, OpenStax (2019), Section 14.6, "Buffers", subsection "Buffer Capacity", <https://openstax.org/books/chemistry-2e/pages/14-6-buffers>: buffer capacity as the amount of acid or base a buffer can take up before the pH changes significantly.
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 1, "Amino Acids and the Role of pH", Section III.B, "Buffers" (buffering within one pH unit of the $pK_a$, and greatest at $\mathrm{pH}=pK_a$).
