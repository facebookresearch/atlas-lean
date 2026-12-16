# Saturation of hexokinase and glucokinase by glucose

The low-$K_M$ hexokinases (isoforms I to III) are modelled by a hyperbolic Michaelis–Menten rate in the glucose concentration, and glucokinase (hexokinase IV) by a sigmoidal Hill rate with coefficient $n>1$. Each rate is half its maximum at its half-saturation constant, and the Hill response at $n=1$ is the Michaelis–Menten rate.

**Setting.** Glucose is phosphorylated by ATP to glucose 6-phosphate, $\mathrm{ATP}+\text{glucose}\to\mathrm{ADP}+\text{glucose 6-phosphate}$. The ATP concentration is held fixed, so the rate $v$ depends on the glucose concentration $s>0$ alone, with $V_{\max}>0$ the maximal rate. Write $\varphi=v/V_{\max}\in(0,1)$. A low-$K_M$ hexokinase has, with $K_M>0$, the [Michaelis–Menten rate law](../../../systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate.md)

$$
v_{\mathrm{MM}}(s)=\frac{V_{\max}\,s}{K_M+s}.
$$

Glucokinase has, with $S_{0.5}>0$ and $n>1$, the [Hill response](../../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill.md) with half-saturation constant $S_{0.5}$ and Hill coefficient $n$,

$$
v_{\mathrm H}(s)=V_{\max}\,\frac{s^{\,n}}{S_{0.5}^{\,n}+s^{\,n}}.
$$

The page takes the parameters as given. They differ between isoforms, species and reviews, and the page states no single value for them. The valid range of $s$ is $s>0$.

**Statement.**

1. $v_{\mathrm{MM}}=V_{\max}/2$ at $s=K_M$, and $v_{\mathrm H}=V_{\max}/2$ at $s=S_{0.5}$.
2. The Hill response at $n=1$ is the Michaelis–Menten rate with $K_M=S_{0.5}$.

## Context

Glucose metabolism. The sources say that the hexokinases I to III have low Michaelis constants for glucose and are inhibited by glucose 6-phosphate, and that hexokinase IV, also called glucokinase, has a low affinity for glucose, sigmoidal kinetics and no inhibition by glucose 6-phosphate. Glucokinase is a monomer, so its cooperativity is kinetic. The enzyme list names the enzyme "hexokinase" (EC 2.7.1.1) and gives "hexokinase type IV glucokinase" among its other names; its separate entry EC 2.7.1.2, "glucokinase", is a group of enzymes of invertebrates and microorganisms that are highly specific for glucose. The page therefore uses "glucokinase" for hexokinase IV of EC 2.7.1.1.

How steeply each rate saturates is stated by two proved pages: going from 10 percent to 90 percent of the maximum takes an 81-fold rise in substrate for the [Michaelis–Menten response](../../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/michaelis-menten-ratio-eq.md) and the factor $81^{1/n}$ for the [Hill response](../../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill-ratio-eq.md) (Goldbeter and Koshland, 1981, Eq. 11). For glucokinase with $n=1.7$ that factor is $81^{1/1.7}\approx13.3$.

The reviews give different parameters. One lists the Michaelis constant for glucose as $0.03$ mM for hexokinase I and $0.003$ mM for hexokinase III, and $6$ mM for hexokinase IV; it also lists $0.3$ mM for hexokinase II, while its text says below $0.2$ mM for the three isoforms, so the page uses no value for isoform II. The same table notes that hexokinase III is inhibited by glucose above $1$ mM, so the hyperbolic rate does not describe it there. Two others give for glucokinase a half-saturation concentration $S_{0.5}$ of about $7.0$ mM and of $7.6$ mM, each with Hill coefficient $1.7$, and $0.4$ mM for the Michaelis constant of MgATP. The page takes none of these numbers as a claim. It does not model inhibition by glucose 6-phosphate, the regulatory protein of glucokinase, tissue distribution, or the kinetics of ATP.

## Depends on

- [Michaelis–Menten rate law](../../../systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate.md)
- [Hill response function](../../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill.md)

## Proof depends on

- [Michaelis–Menten rate law](../../../systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate.md)
- [Hill response function](../../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill.md)
- [Michaelis–Menten response](../../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/michaelis-menten-ratio-eq.md)
- [Hill response coefficient](../../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill-ratio-eq.md)

## Expansion

*Worked values.* They use the stated parameter values only to show the arithmetic. With $K_M=0.03$ mM, $\varphi=5/5.03\approx0.994$ at $5$ mM glucose. With $S_{0.5}=7.6$ mM and $n=1.7$, $\varphi=(5/7.6)^{1.7}/(1+(5/7.6)^{1.7})\approx0.329$ at $5$ mM and $\approx0.615$ at $10$ mM. With $S_{0.5}=7.0$ mM and $n=1.7$ the values are $\approx0.361$ and $\approx0.647$.

## Sources

- Nomenclature Committee of the International Union of Biochemistry and Molecular Biology, *Enzyme Nomenclature*, web edition by G. P. Moss, Queen Mary University of London, <https://iubmb.qmul.ac.uk/enzyme/>: EC 2.7.1.1, hexokinase, ATP $+$ D-hexose $=$ ADP $+$ D-hexose 6-phosphate, other names including hexokinase type IV glucokinase, with the comment that the liver isoenzyme has sometimes been called glucokinase (created 1961); EC 2.7.1.2, glucokinase, ATP $+$ D-glucose $=$ ADP $+$ D-glucose 6-phosphate, a group of enzymes found in invertebrates and microorganisms that are highly specific for glucose (created 1961).
- C. I. Tamas, F. Tamas, A. R. Cehan and A. Balasa, "Hexokinases and glial tumor metabolism: a bridge between bioenergetics and translational oncology", *Oncology Research* 34(11) (2026), <https://doi.org/10.32604/or.2026.079467> (CC BY 4.0), read in the Europe PMC full text of PMC13732387, section "Hexokinase—Functions and Isoforms", subsection "Role and Mechanism of the Hexokinase-Catalyzed Reaction", and Table 1 "Kinetic and Regulatory Characteristics of Human HK Isoforms": Michaelis constant for glucose $0.03$, $0.3$, $0.003$ and $6$ mM for HK1, HK2, HK3 and HK4 (GK), with a footnote on substrate inhibition of HK3 above $1$ mM glucose; the text on isoforms I to III with constants below $0.2$ mM and inhibited by glucose 6-phosphate, and on HK IV with low affinity, sigmoidal kinetics and no inhibition by glucose 6-phosphate.
- N. Rabbani and P. J. Thornalley, "Molecular mechanisms of metabolic dysfunction-associated steatotic liver disease (MASLD): functional analysis of glucose and fructose metabolism pathways", *Clinical Science* 139(21) (2025), <https://doi.org/10.1042/CS20257727> (CC BY), read in the Europe PMC full text of PMC12687463: glucokinase has low affinity for glucose and sigmoidal kinetics reflecting positive cooperativity, $S_{0.5}=7.6$ mM and Hill coefficient $n=1.7$, and $K_M=0.4$ mM for ATP.
- F. M. Matschinsky and D. Porte, "Glucokinase activators (GKAs) promise a new pharmacotherapy for diabetics", *F1000 Medicine Reports* 2 (2010), 43, <https://doi.org/10.3410/M2-43> (CC BY-NC), read in the Europe PMC full text of PMC2950051: glucokinase is a monomer; glucose $S_{0.5}$ about $7.0$ mM, MgATP $K_m=0.4$ mM, sigmoidal glucose dependence with Hill number $1.7$.
