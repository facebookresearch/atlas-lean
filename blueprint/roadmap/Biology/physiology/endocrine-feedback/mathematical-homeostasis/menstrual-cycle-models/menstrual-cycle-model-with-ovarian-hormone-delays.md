# Menstrual cycle model with ovarian-hormone delays

This 13-variable model of the hormonal control of the menstrual cycle lets delayed estradiol and progesterone act on LH synthesis and delayed inhibin act on FSH synthesis. Daily-average LH and FSH drive nine stages of ovarian tissue, from follicles through ovulatory scars to the corpus luteum. It is the system that was fitted to two clinical data sets to study how the cycle's dynamics depend on the data.

**Definition.** The state is $(RP_{LH},LH,RP_{FSH},FSH,MsF,SeF,PrF,Sc_1,Sc_2,Lut_1,\dots,Lut_4)$: the pituitary releasable pools and blood concentrations of LH and FSH, and the tissue masses of the menstrual, secondary and primary follicular stages, two ovulatory scars and four luteal stages. All thirteen state variables are taken non-negative, the rate, gain and saturation constants of (S1)–(S13) positive, and the auxiliary coefficients $e_i,p_i,h_i$ non-negative (an offset such as $p_0$ may be $0$); these are restrictions this page makes (see Expansion), and the delays $d_E,d_P,d_{Ih}$ are non-negative. The ovarian hormones are

$$E_2=e_0+e_1SeF+e_2PrF+e_3Lut_4,\qquad P_4=p_0+p_1Lut_3+p_2Lut_4,\qquad Ih=h_0+h_1PrF+h_2Lut_3+h_3Lut_4 .$$

With delays $d_E,d_P,d_{Ih}$ and blood volume $v$, the pituitary equations are

$$\frac{d}{dt}RP_{LH}=\frac{V_{0,LH}+\dfrac{V_{1,LH}E_2(t-d_E)^8}{Km_{LH}^8+E_2(t-d_E)^8}}{1+P_4(t-d_P)/Ki_{LH,P}}-\frac{k_{LH}[1+c_{LH,P}P_4]RP_{LH}}{1+c_{LH,E}E_2},\qquad \frac{d}{dt}LH=\frac1v\frac{k_{LH}[1+c_{LH,P}P_4]RP_{LH}}{1+c_{LH,E}E_2}-a_{LH}LH,$$

$$\frac{d}{dt}RP_{FSH}=\frac{V_{FSH}}{1+Ih(t-d_{Ih})/Ki_{FSH,Ih}}-\frac{k_{FSH}[1+c_{FSH,P}P_4]RP_{FSH}}{1+c_{FSH,E}E_2^2},\qquad \frac{d}{dt}FSH=\frac1v\frac{k_{FSH}[1+c_{FSH,P}P_4]RP_{FSH}}{1+c_{FSH,E}E_2^2}-a_{FSH}FSH,$$

and the ovarian equations are

$$\frac{d}{dt}MsF=b\,FSH+[c_1FSH-c_2LH^\alpha]MsF,\qquad \frac{d}{dt}SeF=c_2LH^\alpha MsF+[c_3LH^\beta-c_4LH]SeF,\qquad \frac{d}{dt}PrF=c_4LH\,SeF-c_5LH^\gamma PrF,$$

$$\frac{d}{dt}Sc_1=c_5LH^\gamma PrF-d_1Sc_1,\qquad \frac{d}{dt}Sc_2=d_1Sc_1-d_2Sc_2,\qquad \frac{d}{dt}Lut_1=d_2Sc_2-k_1Lut_1,\qquad \frac{d}{dt}Lut_i=k_{i-1}Lut_{i-1}-k_iLut_i\quad(i=2,3,4).$$

## Context

The source identifies $44$ parameters for each of two data sets. It reports that the parameter set fitted to the first data set gives two stable periodic solutions, one fitting normal cycles and one anovulatory, and that the two fitted models behave differently. These are numerical findings. A later version of this system keeps only the inhibin delay and changes the inhibin auxiliary equation: the [menstrual cycle model with inhibin delay](menstrual-cycle-model-with-inhibin-delay.md). Neither page gives clinical guidance.

## Depends on

None.

## Proof depends on

None.

## Expansion

This page is a definition of the system's equations, not of an initial-value problem: a solution needs histories of $E_2$, $P_4$ and $Ih$ over the delays, which the source does not list, so no fully specified evolution problem is asserted. The domain restrictions are admissible: on non-negative states with positive constants the fractional powers of $LH$ are defined and every denominator is positive: the feedback factors of the form $1+\dots$ are at least $1$, and $v$ and $Km_{LH}^8+E_2(t-d_E)^8$ are positive because $v,Km_{LH}>0$. The source lists values only for its six most sensitive parameters, in a sensitivity table; the full fitted parameter sets are in the earlier works it cites (Harris-Clark et al. 2003; Pasteur 2008), which were not read, so no parameter signs are taken from a source here. Well-definedness needs only the non-negativity of $e_i,p_i,h_i$, not their positivity.

## Sources

- J. Selgrade, L. Harris and R. Pasteur, "A model for hormonal control of the menstrual cycle: Structural consistency but sensitivity with regard to data", *Journal of Theoretical Biology* 260(4) (2009) 572–580, <https://doi.org/10.1016/j.jtbi.2009.06.017>; the author's personal copy of the published article, read at <https://selgrade.math.ncsu.edu/YJTBI5607.pdf>: Section 2, the modeling steps, System (S1)–(S13) and the auxiliary equations (A1)–(A3), read in the page images; the comparison of the two fitted models and the report of two stable periodic solutions.
