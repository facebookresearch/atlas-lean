# Saturation of hexokinase and glucokinase by glucose

The low-$K_M$ hexokinases (isoforms I to III) are modelled by a hyperbolic Michaelis–Menten rate in the glucose concentration, and glucokinase (hexokinase IV) by a sigmoidal Hill rate with coefficient $n>1$. The hyperbolic rate needs an 81-fold rise in glucose to go from 10 percent to 90 percent of its maximum, and the Hill rate needs only the factor $81^{1/n}$, about $13$ for $n=1.7$.

**Setting.** Glucose is phosphorylated by ATP to glucose 6-phosphate, $\mathrm{ATP}+\text{glucose}\to\mathrm{ADP}+\text{glucose 6-phosphate}$. The ATP concentration is held fixed, so the rate $v$ depends on the glucose concentration $s>0$ alone, with $V_{\max}>0$ the maximal rate. Write $\varphi=v/V_{\max}\in(0,1)$. A low-$K_M$ hexokinase has, with $K_M>0$, the [Michaelis–Menten rate law](../../../systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate.md)

$$
v_{\mathrm{MM}}(s)=\frac{V_{\max}\,s}{K_M+s}.
$$

Glucokinase has, with $S_{0.5}>0$ and $n>1$, the [Hill response](../../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill.md) with half-saturation constant $S_{0.5}$ and Hill coefficient $n$,

$$
v_{\mathrm H}(s)=V_{\max}\,\frac{s^{\,n}}{S_{0.5}^{\,n}+s^{\,n}}.
$$

The page takes the parameters as given. They differ between isoforms, species and reviews, and the page states no single value for them. The valid range of $s$ is $s>0$.

**Statement.** For $0<\varphi<1$:

1. The glucose concentration at which $v_{\mathrm{MM}}=\varphi V_{\max}$ is $s=K_M\,\varphi/(1-\varphi)$, and the one at which $v_{\mathrm H}=\varphi V_{\max}$ is $s=S_{0.5}\,(\varphi/(1-\varphi))^{1/n}$. Each is $K_M$ or $S_{0.5}$ at $\varphi=\tfrac12$.
2. The ratio of the glucose concentration at $\varphi=0.9$ to that at $\varphi=0.1$ is $81$ for $v_{\mathrm{MM}}$ and $81^{1/n}$ for $v_{\mathrm H}$, which is less than $81$ for every $n>1$. For $n=1.7$ it is about $13.3$.
3. For $n=1$ the Hill rate is the Michaelis–Menten rate with $K_M=S_{0.5}$.
4. The logarithmic sensitivity $\mathrm d\ln v/\mathrm d\ln s$ is $1-\varphi$ for $v_{\mathrm{MM}}$, which is below $1$, and $n(1-\varphi)$ for $v_{\mathrm H}$. The latter exceeds $1$ if and only if $s<S_{0.5}\,(n-1)^{1/n}$; for $n=1.7$ the bound is about $0.81\,S_{0.5}$.

## Context

Undergraduate biochemistry. The sources say that the hexokinases I to III have low Michaelis constants for glucose and are inhibited by glucose 6-phosphate, and that hexokinase IV, also called glucokinase, has a low affinity for glucose, sigmoidal kinetics and no inhibition by glucose 6-phosphate. The enzyme list names the mammalian enzyme "hexokinase" (EC 2.7.1.1) and gives "hexokinase type IV glucokinase" among its other names; its separate entry EC 2.7.1.2, "glucokinase", is a group of enzymes of invertebrates and microorganisms that are highly specific for glucose. The page therefore uses "glucokinase" for hexokinase IV of EC 2.7.1.1.

The reviews give different parameters. One lists the Michaelis constant for glucose as $0.03$ mM for hexokinase I and $0.003$ mM for hexokinase III, and $6$ mM for hexokinase IV; it also lists $0.3$ mM for hexokinase II, while its text says below $0.2$ mM for the three isoforms, so the page uses no value for isoform II. Two others give for glucokinase a half-saturation concentration $S_{0.5}$ of about $7.0$ mM and of $7.6$ mM, each with Hill coefficient $1.7$, and $0.4$ mM for the Michaelis constant of MgATP. The page takes none of these numbers as a claim: items 1 to 4 hold for all parameters in the stated ranges, and the worked values below are computed from them. The page does not model inhibition by glucose 6-phosphate, the regulatory protein of glucokinase, tissue distribution, or the kinetics of ATP.

## Depends on

- [Michaelis–Menten rate law](../../../systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate.md)
- [Hill response function](../../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill.md)

## Proof depends on

- [Michaelis–Menten rate law](../../../systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate.md)
- [Hill response function](../../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill.md)

## Expansion

*Proof.* Item 1: $\varphi=s/(K_M+s)$ gives $s=K_M\varphi/(1-\varphi)$; $\varphi=s^n/(S_{0.5}^n+s^n)$ gives $(s/S_{0.5})^n=\varphi/(1-\varphi)$. Item 2: at $\varphi=0.9$ the ratio $\varphi/(1-\varphi)$ is $9$ and at $\varphi=0.1$ it is $1/9$, so the ratio of glucose concentrations is $9/(1/9)=81$ for the first rate and $81^{1/n}$ for the second, and $81^{1/n}<81$ when $n>1$. For $n=1.7$, $81^{1/1.7}=13.26\ldots$. Item 3: put $n=1$ in $v_{\mathrm H}$. Item 4: $\mathrm d\ln v_{\mathrm{MM}}/\mathrm d\ln s=1-s/(K_M+s)=1-\varphi$. For $v_{\mathrm H}$, $\mathrm d\ln v/\mathrm d\ln s=n-n\,s^n/(S_{0.5}^n+s^n)=n(1-\varphi)$. Since $1-\varphi=S_{0.5}^n/(S_{0.5}^n+s^n)$, the inequality $n(1-\varphi)>1$ is $(n-1)S_{0.5}^n>s^n$.

*Worked values.* They use the stated parameter values only to show the arithmetic, at a glucose concentration of $5$ mM. With $K_M=0.03$ mM, $\varphi=5/5.03\approx0.994$; with $K_M=0.003$ mM, $\varphi\approx0.9994$. With $S_{0.5}=7.6$ mM and $n=1.7$, $\varphi=(5/7.6)^{1.7}/(1+(5/7.6)^{1.7})\approx0.329$ at $5$ mM and $\approx0.615$ at $10$ mM. With $S_{0.5}=7.0$ mM and $n=1.7$ the values are $\approx0.361$ and $\approx0.647$.

## Sources

- Nomenclature Committee of the International Union of Biochemistry and Molecular Biology, *Enzyme Nomenclature*, web edition by G. P. Moss, Queen Mary University of London, <https://iubmb.qmul.ac.uk/enzyme/>: EC 2.7.1.1, hexokinase, ATP $+$ D-hexose $=$ ADP $+$ D-hexose 6-phosphate, other names including hexokinase type IV glucokinase, with the comment that the liver isoenzyme has sometimes been called glucokinase (created 1961); EC 2.7.1.2, glucokinase, ATP $+$ D-glucose $=$ ADP $+$ D-glucose 6-phosphate, a group of enzymes found in invertebrates and microorganisms that are highly specific for glucose (created 1961).
- C. I. Tamas, F. Tamas, A. R. Cehan and A. Balasa, "Hexokinases and glial tumor metabolism: a bridge between bioenergetics and translational oncology", *Oncology Research* 34(11) (2026), <https://doi.org/10.32604/or.2026.079467> (CC BY 4.0), read in the Europe PMC full text of PMC13732387, section "Hexokinase—Functions and Isoforms", subsection "Role and Mechanism of the Hexokinase-Catalyzed Reaction", and Table 1 "Kinetic and Regulatory Characteristics of Human HK Isoforms": Michaelis constant for glucose $0.03$, $0.3$, $0.003$ and $6$ mM for HK1, HK2, HK3 and HK4 (GK), with a footnote on substrate inhibition of HK3 above $1$ mM glucose; the text on isoforms I to III with constants below $0.2$ mM and inhibited by glucose 6-phosphate, and on HK IV with low affinity, sigmoidal kinetics and no inhibition by glucose 6-phosphate.
- N. Rabbani and P. J. Thornalley, "Molecular mechanisms of metabolic dysfunction-associated steatotic liver disease (MASLD): functional analysis of glucose and fructose metabolism pathways", *Clinical Science* 139(21) (2025), <https://doi.org/10.1042/CS20257727> (CC BY), read in the Europe PMC full text of PMC12687463: glucokinase has low affinity for glucose and sigmoidal kinetics reflecting positive cooperativity, $S_{0.5}=7.6$ mM and Hill coefficient $n=1.7$, and $K_M=0.4$ mM for ATP.
- F. M. Matschinsky and D. Porte, "Glucokinase activators (GKAs) promise a new pharmacotherapy for diabetics", *F1000 Medicine Reports* 2 (2010), 43, <https://doi.org/10.3410/M2-43> (CC BY-NC), read in the Europe PMC full text of PMC2950051: glucokinase glucose $S_{0.5}$ about $7.0$ mM, MgATP $K_m=0.4$ mM, sigmoidal glucose dependence with Hill number $1.7$.
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 8, "Introduction to Metabolism and Glycolysis", Section V.A, "Glucose phosphorylation" (subsections 1, "Hexokinases I–III", and 2, "Hexokinase IV").
