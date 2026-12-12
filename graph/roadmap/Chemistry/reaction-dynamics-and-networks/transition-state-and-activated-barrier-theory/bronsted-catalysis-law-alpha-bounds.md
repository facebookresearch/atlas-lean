# Brønsted Catalysis Law and Exponent Bounds

In Eigen's encounter model of proton transfer from a series of acid catalysts to a fixed base, the Brønsted exponent $\alpha=d\log_{10}k/d\log_{10}K_a$ equals $1/(1+10^{\Delta pK})$: it lies strictly between 0 and 1 and rises from 0 to 1 as the transfer becomes thermodynamically unfavourable.

Consider proton transfer from an acid catalyst HA to a substrate base B through the encounter scheme

$$
\mathrm{HA}+\mathrm{B}\ \underset{k_{-D}}{\overset{k_D}{\rightleftharpoons}}\ \mathrm{HA}\cdot\mathrm{B}\ \underset{k_{-p}}{\overset{k_p}{\rightleftharpoons}}\ \mathrm{A}^-\cdot\mathrm{HB}^+\ \underset{k_D}{\overset{k_{-D}}{\rightleftharpoons}}\ \mathrm{A}^-+\mathrm{HB}^+ ,
$$

where all rate constants are positive, the diffusional encounter and separation constants $k_D$ and $k_{-D}$ are the same on both sides and for every catalyst of the series, and the encounter complexes are at quasi-steady state. Write $\Delta pK=pK_a(\mathrm{HB}^+)-pK_a(\mathrm{HA})$, so that the overall equilibrium constant is $K=10^{\Delta pK}$ and, by detailed balance with equal encounter constants on both sides, $k_p/k_{-p}=K$. For a series of catalysts with fixed substrate, $\Delta pK=\log_{10}K_a(\mathrm{HA})+\text{const}$.

Theorem.

1. The steady-state forward rate constant is $k_f=\dfrac{k_D\,k_p}{k_{-D}+k_p+k_{-p}}$, and the reverse rate constant $k_r$ satisfies $k_f/k_r=K$.
2. (Eigen limit.) If $k_p+k_{-p}\to\infty$ relative to $k_{-D}$ with $K$ fixed (proton transfer within the encounter complex much faster than separation), then

    $$
    k_f\to\frac{k_D}{1+10^{-\Delta pK}},\qquad \alpha:=\frac{d\log_{10}k_f}{d\log_{10}K_a(\mathrm{HA})}=\frac{d\log_{10}k_f}{d\,\Delta pK}=\frac{1}{1+10^{\Delta pK}} .
    $$

3. In the Eigen limit $\alpha$ is a strictly decreasing function of $\Delta pK$ with $0 < \alpha < 1$, $\alpha=1/2$ at $\Delta pK=0$, $\alpha\to 0$ as $\Delta pK\to+\infty$ (favourable, diffusion-limited regime $k_f\to k_D$), and $\alpha\to 1$ as $\Delta pK\to-\infty$ (strongly unfavourable regime, $k_f\simeq k_DK$). Thus over a narrow range of catalyst strengths the Brønsted law $\log_{10}k_f=\alpha\log_{10}K_a+\text{const}$ holds with an exponent in $(0,1)$, and the Brønsted plot is curved over a wide range.

The bounds $0 < \alpha < 1$ are a property of this model; experimentally anomalous exponents outside $[0,1]$ are known for some carbon acids, where the assumptions fail.

## Context

The Brønsted catalysis law was the first linear free-energy relation and remains central in physical organic chemistry and enzymology. Eigen's model explains its curvature and the limiting exponents 0 and 1 from diffusion control and microscopic reversibility.

## Depends on

None.

## Proof depends on

None.

## Expansion

Item 1 follows by computing the probability that an encounter complex HA·B proceeds to products before dissociating: a first-step analysis of the two-complex Markov chain gives $k_p/(k_{-D}+k_p+k_{-p})$, multiplied by the encounter rate $k_D$; the reverse rate is obtained symmetrically and the ratio is $(k_D/k_{-D})(k_p/k_{-p})(k_{-D}/k_D)=K$. Item 2 is the limit of $k_p/(k_p+k_{-p})=K/(1+K)$, and differentiating $\log_{10}k_f=\log_{10}k_D-\log_{10}(1+10^{-\Delta pK})$ gives $\alpha=10^{-\Delta pK}/(1+10^{-\Delta pK})$. Item 3 is calculus on the logistic function. Prerequisites are the quasi-steady-state reduction of a linear reaction scheme (or absorption probabilities of a finite Markov chain), detailed balance for the elementary steps, and elementary calculus of $\log_{10}$ and the logistic function.

## Sources

- A. J. Kresge, The Brønsted relation – recent developments, Chem. Soc. Rev. 2 (1973) 475–503. [doi:10.1039/cs9730200475](https://doi.org/10.1039/cs9730200475)
- M. Eigen, Proton transfer, acid-base catalysis, and enzymatic hydrolysis. Part I: Elementary processes, Angew. Chem. Int. Ed. Engl. 3 (1964) 1–19. [doi:10.1002/anie.196400011](https://doi.org/10.1002/anie.196400011)
