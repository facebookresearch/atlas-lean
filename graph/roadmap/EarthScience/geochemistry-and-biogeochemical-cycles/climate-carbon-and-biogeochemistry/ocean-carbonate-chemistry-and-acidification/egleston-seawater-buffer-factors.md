# Egleston carbonate buffer factors and the fixed-bicarbonate minimum magnitude of the saturation-state buffer factor

In the carbonate-alkalinity model the Egleston buffer factors $\gamma_{\mathrm{DIC}}$, $\beta_{\mathrm{DIC}}$, $\omega_{\mathrm{DIC}}$, inverse log-sensitivities of $[\mathrm{CO_2^{\ast}}]$, $[\mathrm{H^+}]$ and $\Omega$ to DIC at fixed alkalinity, share one numerator; at fixed bicarbonate it and $|\omega_{\mathrm{DIC}}|$ are least exactly when DIC equals alkalinity.

Use the reduced carbonate-alkalinity model: fixed $K_1,K_2>0$, positive concentrations $c_0=[\mathrm{CO_2^{\ast}}]$, $c_1=[\mathrm{HCO_3^-}]$ and $c_2=[\mathrm{CO_3^{2-}}]$, $\mathrm{DIC}=c_0+c_1+c_2$ and carbonate alkalinity $A=c_1+2c_2$ (not total alkalinity), related by $c_1=K_1c_0/h$ and $c_2=K_2c_1/h$ with $h=[\mathrm{H^+}]>0$, so that the species are given by the Bjerrum fractions. Hold $[\mathrm{Ca^{2+}}]$ and the solubility product fixed, so that by the definition of the saturation state $\Omega$ is a fixed multiple of $c_2$ and $\partial\ln\Omega=\partial\ln c_2$; hold temperature and salinity fixed, so that $p\mathrm{CO_2}$ is proportional to $c_0$. Regard $h$, $c_0$, $c_1$, $c_2$ and $\Omega$ as functions of $(\mathrm{DIC},A)$ and define, following Egleston, Sabine and Morel,

$$
\gamma_{\mathrm{DIC}}=\Bigl(\frac{\partial\ln c_0}{\partial\,\mathrm{DIC}}\Bigr)_A^{-1},\qquad \beta_{\mathrm{DIC}}=\Bigl(\frac{\partial\ln h}{\partial\,\mathrm{DIC}}\Bigr)_A^{-1},\qquad \omega_{\mathrm{DIC}}=\Bigl(\frac{\partial\ln\Omega}{\partial\,\mathrm{DIC}}\Bigr)_A^{-1},
$$

which have units of concentration. Put $S=c_1+4c_2$ and

$$
P=c_0c_1+4c_0c_2+c_1c_2=\mathrm{DIC}\cdot S-A^2>0 .
$$

**Theorem.** At every state with $c_0,c_1,c_2>0$ the three partial derivatives are nonzero and

$$
\gamma_{\mathrm{DIC}}=\frac{P}{S}=c_0+\frac{c_1c_2}{S},\qquad \beta_{\mathrm{DIC}}=\frac{P}{A},\qquad \omega_{\mathrm{DIC}}=-\frac{P}{c_1},
$$

so $\gamma_{\mathrm{DIC}}>c_0>0$, $\beta_{\mathrm{DIC}}>0$ and $\omega_{\mathrm{DIC}}<0$, and the Revelle factor is $R=(\partial\ln p\mathrm{CO_2}/\partial\ln\mathrm{DIC})_A=\mathrm{DIC}/\gamma_{\mathrm{DIC}}=\mathrm{DIC}\cdot S/P$. Moreover, with $\kappa=K_2/K_1$:

1. $\mathrm{DIC}-A=c_0-c_2$, so $\mathrm{DIC}=A$ if and only if $[\mathrm{CO_2^{\ast}}]=[\mathrm{CO_3^{2-}}]$, if and only if $h=\sqrt{K_1K_2}$;
2. (constrained minimum) $c_0c_2=\kappa c_1^2$, hence $P\ge(2\sqrt{\kappa}+4\kappa)c_1^2$ and $|\omega_{\mathrm{DIC}}|=c_0+c_2+4\kappa c_1\ge(2\sqrt{\kappa}+4\kappa)c_1$, with equality in either inequality if and only if $\mathrm{DIC}=A$.

The minimum in item 2 is taken over states with the same bicarbonate concentration; there is no unconditional minimum, since scaling every $c_i$ by $\lambda>0$ scales the three factors by $\lambda$. Borate, water and nutrient alkalinity, which enter the general formulas through extra terms, are neglected here.

## Depends on

- [Bjerrum carbonate speciation fractions and bicarbonate maximum](bjerrum-carbonate-speciation-fractions.md)
- [Calcium carbonate saturation state Omega and shoaling saturation horizon](calcium-carbonate-saturation-state-omega.md)
- [Revelle buffer factor at fixed alkalinity](../../carbon-cycle-feedbacks-and-impulse-response/revelle-buffer-factor-from-alkalinity.md)
- [Ocean acidification: monotonic H+ increase and carbonate-ion depletion under rising pCO2](ocean-acidification-ph-and-carbonate-ion-depletion.md)

## Proof depends on

- [Bjerrum carbonate speciation fractions and bicarbonate maximum](bjerrum-carbonate-speciation-fractions.md)
- [Calcium carbonate saturation state Omega and shoaling saturation horizon](calcium-carbonate-saturation-state-omega.md)

## Expansion

At fixed $A$ write $A=\mathrm{DIC}\,f(h)$ with $f=\alpha_1+2\alpha_2$ in terms of the Bjerrum fractions. The identities $h\,\partial_h\ln\alpha_0=\alpha_1+2\alpha_2$, $h\,\partial_h\ln\alpha_1=\alpha_2-\alpha_0$ and $h\,\partial_h\ln\alpha_2=-(2\alpha_0+\alpha_1)$ give $hf'(h)=-N$ with $N=\alpha_0\alpha_1+4\alpha_0\alpha_2+\alpha_1\alpha_2=P/\mathrm{DIC}^2>0$. Differentiating $A=\mathrm{DIC}\,f(h)$ at fixed $A$ gives $(\partial\ln h/\partial\,\mathrm{DIC})_A=f/(\mathrm{DIC}\,N)=A/P$. Then $(\partial\ln c_0/\partial\,\mathrm{DIC})_A=(N+f^2)/(\mathrm{DIC}\,N)=S/P$, using $P+A^2=\mathrm{DIC}\cdot S$, and, since $\partial\ln\Omega=\partial\ln c_2$ by the definition of $\Omega$, $(\partial\ln c_2/\partial\,\mathrm{DIC})_A=(N-(2\alpha_0+\alpha_1)f)/(\mathrm{DIC}\,N)=-\alpha_1/(\mathrm{DIC}\,N)=-c_1/P$. The form $P/S=c_0+c_1c_2/S$ is $P=c_0S+c_1c_2$. Item 1 combines $\mathrm{DIC}-A=c_0-c_2$ with $c_0/c_2=h^2/(K_1K_2)$. Item 2 is a constrained calculation: write $P=c_1(c_0+c_2)+4\kappa c_1^2$ and apply the AM–GM inequality $c_0+c_2\ge2\sqrt{c_0c_2}$, with equality if and only if $c_0=c_2$.

## Sources

- E. S. Egleston, C. L. Sabine, and F. M. M. Morel, Revelle revisited: Buffer factors that quantify the response of ocean chemistry to changes in DIC and alkalinity, Global Biogeochem. Cycles 24 (2010), GB1002, [DOI:10.1029/2008GB003407](https://doi.org/10.1029/2008GB003407)
