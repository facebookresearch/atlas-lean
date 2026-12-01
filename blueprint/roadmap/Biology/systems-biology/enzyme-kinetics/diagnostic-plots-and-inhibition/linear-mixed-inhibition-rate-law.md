# Linear mixed-inhibition rate law

The operational rate law of linear reversible inhibition is $v=Vs/\bigl(K_m(1+i/K_{ic})+s(1+i/K_{iu})\bigr)$ in the free substrate and free inhibitor concentrations, with competitive and uncompetitive inhibition constants $K_{ic},K_{iu}\in(0,\infty]$. Its named cases (IUBMB 6.4), which overlap, are competitive, uncompetitive, mixed and pure noncompetitive inhibition.

**Definition.** Let $V>0$ (limiting rate, concentration per time) and $K_m>0$ (Michaelis constant, M), and let $K_{ic},K_{iu}\in(0,\infty]$ (M), with the convention $i/\infty=0$. For free substrate $s\ge0$ and free inhibitor $i\ge0$ (M), the **linear mixed-inhibition rate law** is

$$v(s,i)=\frac{V\,s}{K_m\bigl(1+i/K_{ic}\bigr)+s\bigl(1+i/K_{iu}\bigr)} .$$

At each fixed $i$ it is the [Michaelis–Menten rate law](../michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate.md) in $s$ with apparent constants

$$V^{\mathrm{app}}(i)=\frac{V}{1+i/K_{iu}},\qquad K_m^{\mathrm{app}}(i)=K_m\,\frac{1+i/K_{ic}}{1+i/K_{iu}},\qquad \frac{V^{\mathrm{app}}}{K_m^{\mathrm{app}}}(i)=\frac{V/K_m}{1+i/K_{ic}} .$$

The cases are named by conditions on the constants alone (with $K_{ic}=K_{iu}=\infty$ there is no inhibition); they are not a partition, since pure noncompetitive inhibition is also a subcase of mixed inhibition:

- **competitive**: $K_{ic}<\infty=K_{iu}$;
- **uncompetitive**: $K_{ic}=\infty>K_{iu}$;
- **pure noncompetitive**: $K_{ic}=K_{iu}<\infty$;
- **mixed**: both finite, subdivided as predominantly competitive ($K_{ic}<K_{iu}$), pure noncompetitive ($K_{ic}=K_{iu}$) and predominantly uncompetitive ($K_{ic}>K_{iu}$).

The constants are operational: they are defined by how the inhibitor changes the apparent constants, not as dissociation constants of any particular complex. Here $s$ and $i$ are free concentrations, $v$ is a steady-state initial rate at those concentrations, and the law is linear in the sense that $i$ enters only through factors $(1+i/K)$ in the denominator, not in the sense that some plot is straight.

## Context

Undergraduate to graduate enzymology. For the restricted two-site mechanism, the [steady-state rate law of mixed inhibition](../michaelis-menten-kinetics-and-the-quasi-steady-s/enzyme-inhibition-mechanisms/steady-state-rate-law-of-mixed-inhibition.md) derives this law with $K_{ic}=K_{EI}$ and $K_{iu}=K_{ES.I}$. Other mechanisms give the same law with other meanings of the constants, and depletion of inhibitor by tight binding makes a law in total inhibitor look mixed even for a competitive mechanism, so the case names classify rate laws, not mechanisms.

## Depends on

- [Michaelis–Menten rate law](../michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate.md)

## Proof depends on

None.

## Expansion

This page is a definition. Dividing numerator and denominator by $1+i/K_{iu}$ gives the apparent constants; $V^{\mathrm{app}}/K_m^{\mathrm{app}}$ follows by division. A formal counterpart takes $K_{ic},K_{iu}$ in the extended positive reals, or equivalently the reciprocals $1/K_{ic},1/K_{iu}\in[0,\infty)$, which removes the convention.

## Sources

- NC-IUB Panel on Enzyme Kinetics (A. Cornish-Bowden, H. B. F. Dixon, K. J. Laidler, I. H. Segel, J. Ricard, S. F. Velick and E. C. Webb), "Symbolism and terminology in enzyme kinetics, Recommendations 1981", *European Journal of Biochemistry* 128 (1982) 281–291; web version Section 4.2 (Michaelis–Menten kinetics, limiting rate $V$ and Michaelis constant), Section 6.2 (linear inhibition: factors $(1+[\mathrm I]/K_i)$ in the denominator, "linear" not referring to straight plots) and Section 6.4, Eqs. (21)–(22) (competitive and uncompetitive components, $K_{ic}$ and $K_{iu}$, mixed inhibition and its subdivision into predominantly competitive, pure non-competitive and predominantly uncompetitive; the constants are purely operational), <https://iubmb.qmul.ac.uk/kinetics/ek4t6.html>.
- A. Pesaresi, "Mixed and non-competitive enzyme inhibition: underlying mechanisms and mechanistic irrelevance of the formal two-site model", *Journal of Enzyme Inhibition and Medicinal Chemistry* 38(1) (2023) 2245168, Introduction and Results, Case I (no bijective relation between inhibition type and molecular mechanism; tight-binding inhibitor depletion makes a competitive inhibitor appear mixed), <https://doi.org/10.1080/14756366.2023.2245168>.
