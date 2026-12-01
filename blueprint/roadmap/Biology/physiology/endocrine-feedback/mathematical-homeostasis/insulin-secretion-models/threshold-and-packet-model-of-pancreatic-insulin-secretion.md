# Threshold-and-packet model of pancreatic insulin secretion

This organ model of the pancreas treats it as a population of secretory units, each of which releases a discrete packet of insulin when glycemia reaches its threshold, then becomes refractory: its threshold jumps up and relaxes back, while its packet is refilled toward a level that prolonged glucose stimulation potentiates.

**Definition.** Let $G:[-\tau,\infty)\to(0,\infty)$ (mM) be a given continuous glycemia trajectory, the input sensed by all units and $n=1,\dots,N$ index the secretory units. Each unit has a secretion threshold $B_n(t)$ (mM), a releasable packet size $J_n(t)$ and a potentiation level $D_n(t)$ (pmol/kgBW). Its constants are a resting threshold $G_n$ and a refractory threshold $R_n>G_n$, a recovery rate $\alpha_n>0$, a refill rate $\zeta_n>0$, a decay rate $k_n>0$, a maximal potentiation rate $\rho_n>0$, a half-maximal glycemia $\Gamma_n>0$, an exponent $\gamma_n>0$, a basal packet size $\bar D_n\ge0$ and a delay $\tau\ge0$. A unit *fires* at each time $t$ at which $G(t)\ge B_n(t)$, the source's rule. The definition is restricted to glycemia trajectories for which, for every $n$, the set of such times is discrete, so that each firing is an isolated hit. Between firings,

$$\frac{dB_n}{dt}=-\alpha_n\bigl(B_n-G_n\bigr),\qquad \frac{dJ_n}{dt}=\zeta_n\bigl(D_n-J_n\bigr),\qquad \frac{dD_n}{dt}=-k_n\bigl(D_n-\bar D_n\bigr)+\rho_n\frac{G(t-\tau)^{\gamma_n}}{G(t-\tau)^{\gamma_n}+\Gamma_n^{\gamma_n}},$$

and at a firing time $B_n$ jumps to $R_n$ and $J_n$ to $0$, the unit releasing the packet $J_n$ it held just before. The insulin secretion rate is the sum of these releases, a train of impulses

$$\mathrm{ISR}(t)=\sum_{n=1}^{N}J_n(t^-)\,\delta_{\text{fire},n}(t),$$

with $\delta_{\text{fire},n}$ a unit impulse at each firing time of unit $n$. If $G(t)\to G_b>0$, then

$$D_n(t)\to\frac{\rho_n}{k_n}\,\frac{G_b^{\gamma_n}}{G_b^{\gamma_n}+\Gamma_n^{\gamma_n}}+\bar D_n .$$

## Context

The model reproduces, by simulation, biphasic secretion in the perfused pancreas, ultradian and high-frequency oscillations and intravenous glucose tolerance tests when coupled to glucose and insulin kinetics; these are numerical findings. A basal packet $\bar D_n>0$ is needed for a first-phase peak when stimulation starts from zero glucose.

## Depends on

None.

## Proof depends on

None.

## Expansion

This page covers only part of the source's model. It defines the units' response to a given positive glycemia; the positivity and continuity of $G$ and its definition on $[-\tau,\infty)$, needed for the delayed term and the firing rule, are restrictions this page makes, and initial values of $B_n$, $J_n$ and $D_n$ are not part of the definition. If $G\ge R_n$ on an interval, resetting the threshold to $R_n$ does not end the condition $G\ge B_n$, so the firing times need not be isolated. The source does not say how its rule applies then, and this page excludes such trajectories rather than choosing a convention for them. This page is a definition. The source writes the jumps and releases as terms $(R_n-B_n)\,\delta\chi(\{G(t)<B_n(t)\})$ and $-J_n\,\delta\chi(\{G(t)<B_n(t)\})$, with $\chi$ a characteristic function and $\delta$ a Dirac term, and explains that this notation means that the unit fires whenever glycemia equals or exceeds its threshold, the threshold jumping to $R_n$ and the packet being emptied; the impulsive formulation above is that stated meaning, and the source does not give a measure-theoretic definition of the notation. The limit of $D_n$ is that of a stable scalar linear equation with an input converging to a constant. The potentiation term is a [Hill response](../../../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill.md) of $G(t-\tau)>0$ written out here.

## Sources

- A. De Gaetano, C. Gaz, P. Palumbo and S. Panunzi, "A Unifying Organ Model of Pancreatic Insulin Secretion", *PLOS ONE* 10(11) (2015) e0142344, <https://doi.org/10.1371/journal.pone.0142344>; open-access published text read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC4640662/>: Materials and Methods, "Modelling the pancreas", Eqs (1)–(4), the meaning of the $\delta\chi$ notation, the asymptotic packet size Eq (3) and Remark 1 (the basal packet); displays read in the article's MathML.
