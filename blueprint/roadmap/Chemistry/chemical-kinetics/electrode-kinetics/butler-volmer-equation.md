# Butler–Volmer equation

The Butler–Volmer equation models the net Faradaic current density of one electrode reaction at fixed surface composition as $j(\eta)=j_0\big(e^{\alpha_anf\eta}-e^{-\alpha_cnf\eta}\big)$, $f=F/(RT)$, a difference of anodic and cathodic exponential branches with exchange current density $j_0$.

For the abstract electrode reaction $\mathrm O+n\,e^-\rightleftharpoons\mathrm R$, let $\mathrm O$ and $\mathrm R$ be the oxidized and reduced forms and $n\ge1$ the integer number of electrons transferred. Let $E$ be the electrode potential and $E_{\mathrm{eq}}$ the equilibrium (Nernst) potential of this couple at the specified surface composition. Both use the same reference. The activation overpotential is $\eta=E-E_{\mathrm{eq}}$, in volts. With absolute temperature $T>0$ in K, Faraday constant $F$ in $\mathrm{C\,mol^{-1}}$ and molar gas constant $R$ in $\mathrm{J\,mol^{-1}\,K^{-1}}$, the factor $f=F/(RT)$ is positive and has units $\mathrm{V^{-1}}$.

The **Butler–Volmer equation** is the constitutive model

$$
j(\eta)=j_0\Big(e^{\alpha_anf\eta}-e^{-\alpha_cnf\eta}\Big).
$$

The net current density $j$ and exchange current density $j_0$ are in $\mathrm{A\,m^{-2}}$, with net oxidation counted positive. The anodic and cathodic transfer coefficients $\alpha_a$ and $\alpha_c$ are dimensionless, as are both exponents. The algebraic formula accepts arbitrary real $j_0$, $\alpha_a$, $\alpha_c$, $n$, $f$ and $\eta$. In the physical model, the exchange current density $j_0>0$, the transfer coefficients $\alpha_a,\alpha_c>0$, $n$ and $f$ are held fixed as $\eta$ varies; in particular $j_0$ refers to the specified surface composition. The definition does not require $\alpha_a+\alpha_c=1$. The equation describes activation-controlled kinetics; it neglects mass transport and diffuse-charge effects.

## Remarks

**Source convention.** Bazant (arXiv:1208.1587v5, p. 5, Eq. (27)) counts reduction positively. With $e$ the elementary charge, $k_B$ the Boltzmann constant and $r$ the net reduction rate per active site, the current per site is $I=ner$:

$$
I=I_0\big(e^{-\alpha_cne\eta/(k_BT)}-e^{\alpha_ane\eta/(k_BT)}\big).
$$

Here $I_0$ is the exchange current per site. If $\sigma>0$ is the number of active sites per unit area, the oxidation-positive densities are $j=-\sigma I$ and $j_0=\sigma I_0$; $e/k_B=F/R$ gives the same exponents. If $I_{\mathrm{tot}}$ and $I_{0,\mathrm{tot}}$ are instead the total reduction and exchange currents through area $A>0$, the corresponding area-averaged densities are $j=-I_{\mathrm{tot}}/A$ and $j_0=I_{0,\mathrm{tot}}/A$.

Immediately after Eq. (27), Bazant gives $\alpha_a=1-\alpha$ and $\alpha_c=\alpha$, with symmetry factor $0<\alpha<1$, for a single-step charge-transfer reaction. In particular, these coefficients sum to one for a single-step, one-electron reaction under that parametrization. The parametrization is physical input, not a consequence of the algebraic definition.

**Partial currents and equilibrium.** The anodic partial current density $j_a=j_0e^{\alpha_anf\eta}$ and the signed cathodic one $j_c=-j_0e^{-\alpha_cnf\eta}$ sum to $j(\eta)$; both are in $\mathrm{A\,m^{-2}}$.

At $\eta=0$ the partial current densities balance, $j_a=-j_c=j_0$, so $j(0)=0$; for positive parameters the net
current density vanishes only there, and it is positive exactly for $\eta>0$ and negative exactly for $\eta<0$.
That the net current of this one reaction vanishes at its equilibrium potential is thus a property of the model,
not a definition of equilibrium. A vanishing total current is not enough for equilibrium: the equilibrium value of an
electrode potential is the one reached with no current flowing and all local charge-transfer and chemical
equilibria established. At a mixed potential, for example, two reactions at the same electrode can carry nonzero net current densities of equal magnitude and opposite sign. Their sum is zero even though neither reaction is at its own equilibrium potential (Matsumoto et al., §3.4, Fig. 8).

For $j_0>0$ the ratio of the anodic partial current density to the magnitude of the cathodic one is
$j_a/|j_c|=e^{(\alpha_a+\alpha_c)nf\eta}$. For $n,f>0$ this positive ratio equals $e^{nf\eta}$ for every $\eta$
exactly when $\alpha_a+\alpha_c=1$, an algebraic condition of which the complementary single-step coefficients are the
standard example.

## Context

Undergraduate electrochemistry and the standard kinetic input of battery and fuel-cell models. Microscopic electron-transfer theories (Marcus, Marcus–Hush–Chidsey) give other current–overpotential laws that are compared with it on Tafel plots.

## Sources

- M. Z. Bazant, Theory of chemical kinetics and charge transfer based on nonequilibrium thermodynamics, *Accounts of Chemical Research* 46 (2013), 1144–1160; numbers from arXiv:1208.1587v5, section “Generalized Butler–Volmer kinetics”, Eq. (27) and the single-step relations $\alpha_a=1-\alpha$, $\alpha_c=\alpha$. [arXiv:1208.1587v5](https://arxiv.org/abs/1208.1587v5); [doi:10.1021/ar300145c](https://doi.org/10.1021/ar300145c)
- E. R. Cohen, T. Cvitaš, J. G. Frey, B. Holmström, K. Kuchitsu, R. Marquardt, I. Mills, F. Pavese, M. Quack, J. Stohner, H. L. Strauss, M. Takami and A. J. Thor, *Quantities, Units and Symbols in Physical Chemistry* (IUPAC Green Book), 3rd ed., RSC Publishing, 2007, §2.13, pp. 70–72: equilibrium and Nernst potentials (notes 17–18), the signed normal current density and exchange current (notes 22–23), the electron number as a positive integer (note 15) and the transfer coefficients (note 25), and the table entry for overpotential. The physical-constants table on p. 111 gives the units of $F$ and $R$. [doi:10.1039/9781847557889](https://doi.org/10.1039/9781847557889); [IUPAC PDF](https://iupac.org/wp-content/uploads/2019/05/IUPAC-GB3-2012-2ndPrinting-PDFsearchable.pdf)
- K. Matsumoto et al., [Electrode Potentials Part 1: Fundamentals and Aqueous Systems](https://www.jstage.jst.go.jp/article/electrochemistry/90/10/90_22-66075/_html/-char/en), *Electrochemistry* 90 (2022), 102001, §3.4, “Mixed potentials,” especially Fig. 8: different reaction currents can cancel at open circuit.
