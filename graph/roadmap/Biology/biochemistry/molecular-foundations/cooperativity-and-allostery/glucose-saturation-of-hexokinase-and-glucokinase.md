# Saturation of hexokinase and glucokinase by glucose

The low-$K_M$ hexokinases (isoforms I to III) are modelled by a hyperbolic Michaelis–Menten rate in the glucose concentration, whose half-saturation at $s=K_M$ is recorded in [Michaelis constant is the half-saturation substrate level](../../../systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate-michaelis-constant.md), and glucokinase (hexokinase IV) is modelled by a sigmoidal Hill rate with coefficient $n>1$. The Hill rate equals half its maximum at $s=S_{0.5}$, and at $n=1$ it reduces to the Michaelis–Menten rate.

**Setting.** Glucose is phosphorylated by ATP to glucose 6-phosphate, $\mathrm{ATP}+\text{glucose}\to\mathrm{ADP}+\text{glucose 6-phosphate}$. The ATP concentration is held fixed, so the rate $v$ depends on the glucose concentration $s>0$ alone, with $V_{\max}>0$ the maximal rate. A low-$K_M$ hexokinase has, with $K_M>0$, the [Michaelis–Menten rate law](../../../systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate.md)

$$
v_{\mathrm{MM}}(s)=\frac{V_{\max}\,s}{K_M+s}.
$$

Glucokinase has, with $S_{0.5}>0$ and $n>1$, the [Hill response](../../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill.md) with half-saturation constant $S_{0.5}$ and Hill coefficient $n$,

$$
v_{\mathrm H}(s)=V_{\max}\,\frac{s^{\,n}}{S_{0.5}^{\,n}+s^{\,n}}.
$$

The page takes the parameters as given. They differ between isoforms, species and reviews, and the page states no single value for them. The valid range of $s$ is $s>0$.

**Statement.**

1. $v_{\mathrm H}(S_{0.5})=V_{\max}/2$.
2. The Hill response at $n=1$ is the Michaelis–Menten rate with $K_M=S_{0.5}$.

## Depends on

- [Michaelis–Menten rate law](../../../systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate.md)
- [Hill response function](../../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill.md)

## Proof depends on

- [Michaelis–Menten rate law](../../../systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate.md)
- [Hill response function](../../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill.md)

## Remarks

The source's claims beyond the statement above.

- *Isoform kinetics and naming.* Tamas et al. (section Hexokinase—Functions and Isoforms, subsection Role and Mechanism of the Hexokinase-Catalyzed Reaction, and Table 1) report that hexokinases I to III have low Michaelis constants for glucose (below $0.2$ mM in the text; Table 1 lists $0.03$ mM for HK1, $0.3$ mM for HK2 and $0.003$ mM for HK3, with a table footnote noting in vitro substrate inhibition of HK3 above $1$ mM glucose) and are inhibited by glucose 6-phosphate, whereas hexokinase IV (glucokinase) has low glucose affinity ($6$ mM in Table 1), sigmoidal kinetics and no inhibition by glucose 6-phosphate. Matschinsky and Porte (section The role of GK in glucose homeostasis) describe glucokinase as a monomeric enzyme with glucose $S_{0.5}$ near $7.0$ mM, Hill coefficient $1.7$ and MgATP $K_m=0.4$ mM. Rabbani and Thornalley (section Glucose metabolism in hepatocytes) report low glucose affinity and sigmoidal kinetics reflecting positive cooperativity, with $S_{0.5}=7.6$ mM, Hill coefficient $n=1.7$ and ATP $K_M=0.4$ mM. The IUBMB Enzyme Nomenclature list enters hexokinase as EC 2.7.1.1 (listing hexokinase type IV glucokinase among its synonyms and noting that the liver isoform is often called glucokinase), while its separate EC 2.7.1.2 glucokinase entry covers glucose-specific enzymes of invertebrates and microorganisms.
- *Related proved pages.* Half-saturation of the Michaelis–Menten rate at $s=K_M$ is proved in [Michaelis constant is the half-saturation substrate level](../../../systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate-michaelis-constant.md). The substrate fold-change from 10 percent to 90 percent of maximal rate is proved as 81 in [Michaelis–Menten response](../../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/michaelis-menten-ratio-eq.md) and as $81^{1/n}$ in [Hill response coefficient](../../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill-ratio-eq.md).

## Sources

- Nomenclature Committee of the International Union of Biochemistry and Molecular Biology, *Enzyme Nomenclature*, web edition by G. P. Moss, Queen Mary University of London, <https://iubmb.qmul.ac.uk/enzyme/>: EC 2.7.1.1, hexokinase, ATP $+$ D-hexose $=$ ADP $+$ D-hexose 6-phosphate, listing hexokinase type IV glucokinase among alternate names and noting that the liver isoform is often called glucokinase (created 1961); EC 2.7.1.2, glucokinase, ATP $+$ D-glucose $=$ ADP $+$ D-glucose 6-phosphate, covering glucose-specific enzymes of invertebrates and microorganisms (created 1961).
- C. I. Tamas, F. Tamas, A. R. Cehan and A. Balasa, "Hexokinases and glial tumor metabolism: a bridge between bioenergetics and translational oncology", *Oncology Research* 34(11) (2026), <https://doi.org/10.32604/or.2026.079467> (CC BY 4.0), read in the Europe PMC full text of PMC13732387, section Hexokinase—Functions and Isoforms, subsection Role and Mechanism of the Hexokinase-Catalyzed Reaction, and Table 1: Michaelis constants for glucose ($0.03$, $0.3$, $0.003$ and $6$ mM for HK1, HK2, HK3 and HK4/GK), Table 1 footnote on in vitro substrate inhibition of HK3 above $1$ mM glucose, and text on isoforms I–III versus HK IV.
- N. Rabbani and P. J. Thornalley, "Molecular mechanisms of metabolic dysfunction-associated steatotic liver disease (MASLD): functional analysis of glucose and fructose metabolism pathways", *Clinical Science* 139(21) (2025), <https://doi.org/10.1042/CS20257727> (CC BY), read in the Europe PMC full text of PMC12687463, section Glucose metabolism in hepatocytes: glucokinase glucose affinity, sigmoidal kinetics reflecting positive cooperativity, $S_{0.5}=7.6$ mM, Hill coefficient $n=1.7$ and ATP $K_M=0.4$ mM.
- F. M. Matschinsky and D. Porte, "Glucokinase activators (GKAs) promise a new pharmacotherapy for diabetics", *F1000 Medicine Reports* 2 (2010), 43, <https://doi.org/10.3410/M2-43> (CC BY-NC), read in the Europe PMC full text of PMC2950051, section The role of GK in glucose homeostasis: monomeric glucokinase, glucose $S_{0.5}$ about $7.0$ mM, MgATP $K_m=0.4$ mM and sigmoidal glucose dependence with Hill coefficient $1.7$.
