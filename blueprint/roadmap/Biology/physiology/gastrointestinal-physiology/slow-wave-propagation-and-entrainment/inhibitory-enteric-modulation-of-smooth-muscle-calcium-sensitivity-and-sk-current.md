# Inhibitory enteric modulation of smooth-muscle calcium sensitivity and SK current

Athavale and collaborators model efferent enteric neural regulation of the distal stomach by steady-state modulation
terms acting on coupled interstitial cells of Cajal (ICC) and smooth muscle cells (SMC). This page specifies only the
inhibitory modulation of the SMC calcium sensitivity and small-conductance calcium-activated potassium current; it is
not a complete definition of the adopted cell models.

The SMC receives the gap-junction current $I_{couple}=g_{couple}(V_{ICC}-V_{SMC})$ from the ICC, and its active tension is
$T=T_0 Ca_i^h/(Ca_i^h+Ca_{50}^h)$. Inhibitory stimulation at frequency $f_i\in[0,10]$ Hz acts through

$$w_{iSMC}=\frac{1-\exp(-p_{iSMC}f_i/f_{\max})}{1-\exp(-p_{iSMC})},\qquad
S_{iCa50}=k_{iCa50}w_{iSMC},\qquad S_{iSK}=k_{iSK}w_{iSMC}.$$

Here $f_{\max}$ is the maximum modelled input stimulation frequency fitted by the source from experimental values;
its numerical value is not given, and it is not identified with 10 Hz. As explicit page domains, take
$f_{\max}>0$, $p_{iSMC}\ne0$, $Ca_i\ge0$, $Ca_0,Ca_{SK},h,n_{SK}>0$, and
$k_{iCa50},k_{iSK},g_{couple},g_{SK},T_0\ge0$. These restrictions keep the displayed denominators defined.
The modulation terms act by

$$Ca_{50}=Ca_0(1+S_{iCa50}),\qquad I_{SK}=g_{SK}d_{SK}S_{iSK}(V_{SMC}-E_K),$$

$$\dot d_{SK}=\frac{d_{SK\infty}-d_{SK}}{\tau_{SK}},\qquad
\tau_{SK}=\frac{1}{0.047Ca_i+0.013},\qquad
d_{SK\infty}=\frac{0.81Ca_i}{Ca_i^{n_{SK}}+Ca_{SK}^{n_{SK}}},$$

with the numerical constants in the source's units. The remaining currents and fluxes are supplied by the base cell
models and are not specified here.

## Scope

The source also discusses ICC modulation. Its prose and receptor equations use the modulated IP$_3$ quantity
inconsistently as a production rate and as a concentration, so no ICC IP$_3$ modulation law is asserted here. The ICC
inhibitory weight has a separate unresolved placement of $f_{\max}$ in its printed formula and is likewise excluded.

## Depends on

## Proof depends on

## Sources

- O. N. Athavale, R. Avci, A. R. Clark, M. R. Di Natale, X. Wang, J. B. Furness, Z. Liu, L. K. Cheng, P. Du, "Neural regulation of slow waves and phasic contractions in the distal stomach: a mathematical model", *Journal of Neural Engineering* 20(6) (2023), 066040, sections 2.2–2.4, Eqs. (1)–(2), (5)–(6), (9) and (16)–(20), <https://doi.org/10.1088/1741-2552/ad1610>; equations read from the JATS MathML of the PubMed Central copy.
