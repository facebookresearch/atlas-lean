# Pure noncompetitive inhibition

In pure noncompetitive inhibition ($K_{ic}=K_{iu}=K_i$) the inhibitor scales the whole rate curve by $1/(1+i/K_i)$ while the Michaelis constant is unchanged.

**Setting.** Take the [linear mixed-inhibition rate law](linear-mixed-inhibition-rate-law.md) in its pure noncompetitive case $K_{ic}=K_{iu}=K_i\in(0,\infty)$, with $V,K_m>0$, free substrate $s>0$ and free inhibitor $i\ge0$.

**Statement.** For all $s>0$ and $i\ge0$, $K_m^{\mathrm{app}}=K_m$, $V^{\mathrm{app}}=V/(1+i/K_i)$ and

$$v(s,i)=\frac{1}{1+i/K_i}\cdot\frac{V\,s}{K_m+s}=\frac{v(s,0)}{1+i/K_i}.$$

Pure noncompetitive inhibition is a special case of mixed inhibition, distinct from the uncompetitive case: here the inhibitor lowers $V/K_m$ and $V$ by the same factor, there it lowers $V$ and $K_m$ by the same factor.

## Context

Undergraduate to graduate enzymology. The double-reciprocal pattern of this case (a common point on the $1/s$ axis) is stated on [double-reciprocal lines under linear mixed inhibition](double-reciprocal-lines-under-linear-mixed-inhibition.md). For the restricted two-site mechanism the [mixed-inhibition steady state](../michaelis-menten-kinetics-and-the-quasi-steady-s/enzyme-inhibition-mechanisms/steady-state-rate-law-of-mixed-inhibition.md) gives this case exactly when the two inhibitor dissociation constants are equal, $K_{EI}=K_{ES.I}$, which means that bound substrate does not change inhibitor binding; other mechanisms can produce the same law. Older texts call this case simply "noncompetitive inhibition", a name also used for mixed inhibition in general, so the qualifier "pure" or the explicit condition $K_{ic}=K_{iu}$ avoids an ambiguity.

## Depends on

- [Linear mixed-inhibition rate law](linear-mixed-inhibition-rate-law.md)

## Proof depends on

- [Linear mixed-inhibition rate law](linear-mixed-inhibition-rate-law.md)

## Expansion

With $K_{ic}=K_{iu}=K_i$, the denominator of the mixed law is $(1+i/K_i)(K_m+s)$. Factor out $1+i/K_i$; the resulting Michaelis–Menten curve has the same $K_m$ and its limiting rate divided by that factor.

## Sources

- NC-IUB Panel on Enzyme Kinetics (A. Cornish-Bowden, H. B. F. Dixon, K. J. Laidler, I. H. Segel, J. Ricard, S. F. Velick and E. C. Webb), "Symbolism and terminology in enzyme kinetics, Recommendations 1981", *European Journal of Biochemistry* 128 (1982) 281–291; web version Section 6.4, <https://iubmb.qmul.ac.uk/kinetics/ek4t6.html> (Eqs. (21)–(22); mixed inhibition with $K_{ic}=K_{iu}$ may be called pure non-competitive inhibition; the classical term non-competitive inhibition is ambiguous and discouraged).
- A. Pesaresi, "Mixed and non-competitive enzyme inhibition: underlying mechanisms and mechanistic irrelevance of the formal two-site model", *Journal of Enzyme Inhibition and Medicinal Chemistry* 38(1) (2023) 2245168, Introduction (non-competitive and mixed inhibition are operational types that do not determine a molecular mechanism), <https://doi.org/10.1080/14756366.2023.2245168>.
