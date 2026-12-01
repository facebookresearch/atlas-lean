# KNDy network model with network excitability

This mean-field model of the arcuate kisspeptin (KNDy) neuron population, the GnRH pulse generator, couples the population's average firing rate to the two neuropeptides it secretes: neurokinin B, which excites the network, and dynorphin, which represses neurokinin B secretion. A network-excitability parameter scales the population's synaptic input.

**Definition.** Let $D(t)\ge0$ and $N(t)\ge0$ be the average concentrations (nM) of dynorphin and neurokinin B secreted by the population and $v(t)\ge0$ its average firing rate (spikes/min). With positive constants $d_D,d_N,d_v$ (timescales), $k_D,k_N$ (signalling strengths), $K_v,K_D,K_N$ (half-maximal levels), $v_0$ (maximal rate of firing-rate increase), $k_v$ (network excitability), a basal activation $0<b<1$ and a constant $e$ (NKB-independent contribution to excitability), the model is

$$\frac{dD}{dt}=f_D(v)-d_DD,\qquad \frac{dN}{dt}=f_N(v,D)-d_NN,\qquad \frac{dv}{dt}=f_v(v,N)-d_vv,$$

with secretion rates

$$f_D(v)=k_D\,\frac{v^2}{v^2+K_v^2},\qquad f_N(v,D)=k_N\,\frac{v^2}{v^2+K_v^2}\,\frac{K_D^2}{D^2+K_D^2},$$

and firing-rate drive

$$f_v(v,N)=v_0\,\frac{1-\exp(-I)}{1+\exp(-I)},\qquad I=-\log\frac{1-b}{1+b}+k_v\Bigl(e+\frac{N^2}{N^2+K_N^2}\Bigr)v .$$

Activity stimulates secretion of both peptides, dynorphin represses neurokinin B secretion, and neurokinin B raises the synaptic input $I$; the factor $(1-\exp(-I))/(1+\exp(-I))=\tanh(I/2)$ saturates at $1$.

## Context

The model is a modified version of an earlier three-variable model of the same population, which it extends by the excitability $k_v$ and the basal activation $b$. In the source, $k_D$, $k_N$, $k_v$ and $b$ are inferred, separately for two phases of the estrous cycle, by approximate Bayesian computation from mean LH inter-pulse intervals, and the remaining constants are fixed from the literature; the inferred values and the conclusions about which parameters change across the cycle are statistical findings about the model fitted to those data.

## Depends on

None.

## Proof depends on

None.

## Expansion

This page is a definition. The two activity factors are [Hill responses](../../../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill.md) of $v$ and $N$ with coefficient $2$, and the dynorphin factor is $1$ minus one, written out so that the page needs no convention for them. The source's prior $\log_{10}b\in(-3,0)$ gives $10^{-3}<b<1$. This page uses the broader restriction $0<b<1$, on which the logarithm in $I$ is defined; it is not the exact prior range. The source prints the arguments of the rate functions with acute accents, $f_D(\acute v)$, $f_N(\acute v,\acute D)$ and $f_v(\acute v,\acute N)$, and in the expression for $I$ mixes the accented $\acute v$ with an unaccented $N$. This page reads the accented letters as dummy arguments of the functions, which coincide with the states $v$, $D$, $N$ once the functions are composed in the equations, and writes them unaccented.

## Sources

- M. Voliotis, X. F. Li, R. A. De Burgh, G. Lass, D. Ivanova, C. McIntyre, K. O'Byrne and K. Tsaneva-Atanasova, "Modulation of pulsatile GnRH dynamics across the ovarian cycle via changes in the network excitability and basal activity of the arcuate kisspeptin network", *eLife* 10 (2021) e71252, <https://doi.org/10.7554/elife.71252>; open-access published text read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC8651288/>: Materials and methods, "Mathematical model of the KNDy network", Eqs (1)–(3), the secretion rates $f_D$, $f_N$ and the drive $f_v$ with input $I$; Table 1 (parameter meanings and units); "Parameter inference" (the inferred parameters and their log-uniform priors); displays read in the article's MathML.
