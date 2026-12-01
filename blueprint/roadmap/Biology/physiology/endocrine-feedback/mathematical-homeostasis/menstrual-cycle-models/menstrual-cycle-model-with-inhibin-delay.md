# Menstrual cycle model with inhibin delay

This model of the hormonal control of the menstrual cycle tracks daily average levels. The pituitary pools and blood concentrations of LH and FSH are coupled to nine stages of ovarian tissue, from recruited follicles through the corpus luteum. The ovarian hormones estradiol, progesterone and inhibin are proportional to the masses of the stages that produce them. Inhibin suppresses FSH synthesis after a delay.

**Definition.** The state is $(RP_{LH},LH,RP_{FSH},FSH,ReF,SeF,PrF,Ov_1,Ov_2,Lut_1,\dots,Lut_4)$. Here $RP_{LH},RP_{FSH}$ are the pituitary amounts of LH and FSH, $LH,FSH$ their blood concentrations, and the other variables the tissue masses of the ovarian stages. All thirteen state variables are taken non-negative, a restriction this page makes (see Expansion), and the parameters are positive constants as in the source's Table 1, except $p_0=0$. The ovarian hormones are given by the auxiliary equations

$$E_2=e_0+e_1SeF+e_2PrF+e_3Lut_4,\qquad P_4=p_0+p_1Lut_3+p_2Lut_4,\qquad Inh=h_0+h_1PrF+h_2Lut_2+h_3Lut_3 .$$

With a delay $\tau>0$ and blood volume $v$, the pituitary equations are

$$\frac{d}{dt}RP_{LH}=\frac{V_{0,LH}+\dfrac{V_{1,LH}E_2^8}{Km_{LH}^8+E_2^8}}{1+P_4/Ki_{LH,P}}-\frac{k_{LH}[1+c_{LH,P}P_4]RP_{LH}}{1+c_{LH,E}E_2},\qquad \frac{d}{dt}LH=\frac1v\frac{k_{LH}[1+c_{LH,P}P_4]RP_{LH}}{1+c_{LH,E}E_2}-a_{LH}LH,$$

$$\frac{d}{dt}RP_{FSH}=\frac{V_{FSH}}{1+Inh(t-\tau)/Ki_{FSH,Inh}}-\frac{k_{FSH}[1+c_{FSH,P}P_4]RP_{FSH}}{1+c_{FSH,E}E_2^2},\qquad \frac{d}{dt}FSH=\frac1v\frac{k_{FSH}[1+c_{FSH,P}P_4]RP_{FSH}}{1+c_{FSH,E}E_2^2}-a_{FSH}FSH,$$

and the ovarian equations are

$$\frac{d}{dt}ReF=b\,FSH+[c_1FSH-c_2LH^\alpha]ReF,\qquad \frac{d}{dt}SeF=c_2LH^\alpha ReF+[c_3LH^\beta-c_4LH]SeF,$$

$$\frac{d}{dt}PrF=c_4LH\,SeF-c_5LH^\gamma PrF,\qquad \frac{d}{dt}Ov_1=c_5LH^\gamma PrF-d_1Ov_1,\qquad \frac{d}{dt}Ov_2=d_1Ov_1-d_2Ov_2,$$

$$\frac{d}{dt}Lut_1=d_2Ov_2-k_1Lut_1,\qquad \frac{d}{dt}Lut_i=k_{i-1}Lut_{i-1}-k_iLut_i\quad(i=2,3,4).$$

## Context

The model has $42$ parameters, whose fitted values the source lists in its Table 1 (all positive except $p_0=0$). The Hill term in $E_2$ gives the biphasic effect of estradiol on LH: it inhibits release but, at high levels, promotes synthesis.

For the fitted values the system has a stable $28$-day periodic solution that matches daily hormone data, and the $36$-hour inhibin delay improves the fit. The source's saddle-node, transcritical and degenerate Hopf bifurcations, found by numerical continuation in three parameters, are numerical findings. The model describes average daily hormone levels and gives no clinical recommendation.

## Depends on

None.

## Proof depends on

None.

## Expansion

This page is a definition of the system's equations, not of an initial-value problem. Because of the delay, a solution needs the history of $Inh$, and so of $PrF$, $Lut_2$ and $Lut_3$, on $[-\tau,0]$; the source gives only initial values of the $13$ state variables at the start of its simulations, so no fully specified evolution problem is asserted. The non-negative domain is an admissible restriction: on it the fractional powers $LH^\alpha$, $LH^\beta$, $LH^\gamma$ are defined and every denominator is positive: the feedback factors of the form $1+\dots$ are at least $1$, and $v$ and $Km_{LH}^8+E_2^8$ are positive because $v,Km_{LH}>0$, and it is the set on which the variables are amounts, concentrations and tissue masses.

## Sources

- A. Margolskee and J. F. Selgrade, "Dynamics and bifurcation of a model for hormonal control of the menstrual cycle with inhibin delay", *Mathematical Biosciences* 234(2) (2011) 95–107, <https://doi.org/10.1016/j.mbs.2011.09.001>; the author's personal copy of the published article, read at <https://selgrade.math.ncsu.edu/MBS7180reprint.pdf>: Section 2, the auxiliary equations (A1)–(A3), System (S1)–(S13) and Table 1; Section 3, the inhibin delay and the simulation initial values. The displays were read in the page images.
