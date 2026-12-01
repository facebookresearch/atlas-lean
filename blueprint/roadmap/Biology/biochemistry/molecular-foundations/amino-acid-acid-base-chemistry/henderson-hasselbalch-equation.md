# Henderson–Hasselbalch equation

For one acid–base pair $\mathrm{HA}\rightleftharpoons\mathrm H^++\mathrm A^-$ at equilibrium, $\mathrm{pH}=pK_a+\log_{10}([\mathrm A^-]/[\mathrm{HA}])$. Equivalently the deprotonated fraction is $1/(1+10^{pK_a-\mathrm{pH}})$, a strictly increasing function of pH that equals one half exactly at $\mathrm{pH}=pK_a$.

**Setting.** A single ionizable group exists in a protonated form HA and a deprotonated form $\mathrm A^-$ (the charges may be shifted by a constant, as for $\mathrm{RNH_3^+}\rightleftharpoons\mathrm{RNH_2}$). With ideal activities, concentrations in M, an acid dissociation constant $K_a>0$, hydrogen-ion concentration $h>0$, $\mathrm{pH}=-\log_{10}h$ and $pK_a=-\log_{10}K_a$, equilibrium means

$$h\,[\mathrm A^-]=K_a\,[\mathrm{HA}],\qquad [\mathrm{HA}]+[\mathrm A^-]=C>0 .$$

**Statement.**

1. If $[\mathrm{HA}]>0$ and $[\mathrm A^-]>0$, then

$$\mathrm{pH}=pK_a+\log_{10}\frac{[\mathrm A^-]}{[\mathrm{HA}]}.$$

2. The deprotonated fraction $\alpha=[\mathrm A^-]/C$ is

$$\alpha(\mathrm{pH})=\frac{1}{1+10^{\,pK_a-\mathrm{pH}}},\qquad 1-\alpha(\mathrm{pH})=\frac{1}{1+10^{\,\mathrm{pH}-pK_a}} .$$

3. $\alpha$ is strictly increasing in pH with $\alpha\to0$ as $\mathrm{pH}\to-\infty$ and $\alpha\to1$ as $\mathrm{pH}\to\infty$, and $\alpha=1/2$ (equal amounts of HA and $\mathrm A^-$) if and only if $\mathrm{pH}=pK_a$.

The pH here is the pH of the solution, set by everything in it; the equation relates it to one pair's ratio and does not by itself predict the pH of a solution prepared from given amounts. Item 3 is the shape of one leg of a titration curve read as fraction titrated against pH.

## Context

Undergraduate chemistry and biochemistry. For an amino acid each macroscopic dissociation step is one such pair: for alanine at pH 9.00 the second step, $pK_a=9.69$, gives $[\mathrm A^-]/[\mathrm{HA}]=10^{-0.69}\approx0.20$, so about 17% of the alanine molecules are deprotonated and 83% are zwitterions. Treating the two steps of a diprotic acid separately is an approximation that is accurate when their $pK_a$ values are far apart; the exact multi-step model is the [proton binding polynomial](proton-binding-polynomial-and-mean-charge.md).

## Depends on

None.

## Proof depends on

None.

## Expansion

Item 1: divide the equilibrium relation by $h[\mathrm{HA}]$ and take $\log_{10}$. Item 2: $[\mathrm A^-]=(K_a/h)[\mathrm{HA}]$, so $\alpha=(K_a/h)/(1+K_a/h)=1/(1+h/K_a)$ and $h/K_a=10^{pK_a-\mathrm{pH}}$. Item 3: $10^{pK_a-\mathrm{pH}}$ is a strictly decreasing bijection of $\mathbb R$ onto $(0,\infty)$, and $\alpha=1/2$ exactly when it equals $1$. The same formula is the [single-class binding isotherm](../ligand-binding-equilibria/single-class-binding-isotherm.md) for the proton as ligand, read for the unbound form.

## Sources

- J. McMurry, *Organic Chemistry*, OpenStax (2023), Section 26.2 "Amino Acids and the Henderson–Hasselbalch Equation: Isoelectric Points": the equation $\mathrm{pH}=pK_a+\log([\mathrm A^-]/[\mathrm{HA}])$, equal amounts at $\mathrm{pH}=pK_a$, the alanine calculation at pH 9.00 with $[\mathrm A^-]+[\mathrm{HA}]=1.00$ M (83% and 17%), and the titration curve with each leg computed separately (Figure 26.2), <https://openstax.org/books/organic-chemistry/pages/26-2-amino-acids-and-the-henderson-hasselbalch-equation-isoelectric-points>.
- L. P. Kozlowski, "IPC – Isoelectric Point Calculator", *Biology Direct* 11 (2016), 55, <https://doi.org/10.1186/s13062-016-0159-9>; open-access copy read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC5075173/>, Methods, Eqs. 1 and 2 (charges $-1/(1+10^{pK-\mathrm{pH}})$ and $+1/(1+10^{\mathrm{pH}-pK})$ of an acidic and a basic group from the Henderson–Hasselbalch equation).
