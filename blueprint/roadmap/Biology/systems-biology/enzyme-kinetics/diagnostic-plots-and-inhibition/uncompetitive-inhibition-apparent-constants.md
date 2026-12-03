# Uncompetitive inhibition

In uncompetitive inhibition the inhibitor divides both the limiting rate and the Michaelis constant by the same factor $1+i/K_{iu}$, so their ratio is unchanged.

**Setting.** Take the [linear mixed-inhibition rate law](linear-mixed-inhibition-rate-law.md) in its uncompetitive case $K_{ic}=\infty$, $K_{iu}\in(0,\infty)$, with $V,K_m>0$, free substrate $s>0$ and free inhibitor $i\ge0$:

$$v(s,i)=\frac{V\,s}{K_m+s\,(1+i/K_{iu})},\qquad f=1+\frac{i}{K_{iu}} .$$

**Statement.** $V^{\mathrm{app}}=V/f$ and $K_m^{\mathrm{app}}=K_m/f$, so $V^{\mathrm{app}}/K_m^{\mathrm{app}}=V/K_m$ for every $i\ge0$. For $i>0$ the apparent Michaelis constant is lower than $K_m$.

## Context

Undergraduate to graduate enzymology. The double-reciprocal pattern of this case (parallel lines) is stated, with the other cases, on [double-reciprocal lines under linear mixed inhibition](double-reciprocal-lines-under-linear-mixed-inhibition.md). For the uncompetitive mechanism, in which inhibitor binds only the enzyme–substrate complex, the [mixed-inhibition steady state](../michaelis-menten-kinetics-and-the-quasi-steady-s/enzyme-inhibition-mechanisms/steady-state-rate-law-of-mixed-inhibition.md) gives this law with $K_{iu}=K_{ES.I}$; parallel lines alone do not establish that mechanism. Uncompetitive inhibition is the limiting case of mixed inhibition in which the competitive component vanishes; the IUBMB recommendations discourage the term "non-competitive inhibition" partly because it suggests that mixed inhibition is the antithesis of competitive inhibition, a description that "applies more accurately to uncompetitive inhibition".

## Depends on

- [Linear mixed-inhibition rate law](linear-mixed-inhibition-rate-law.md)

## Proof depends on

- [Linear mixed-inhibition rate law](linear-mixed-inhibition-rate-law.md)

## Expansion

Use the apparent-constant formulas of the linear mixed-inhibition law with $1/K_{ic}=0$ and $f=1+i/K_{iu}$. Both apparent constants are divided by $f$, so their ratio is unchanged.

## Sources

- NC-IUB Panel on Enzyme Kinetics (A. Cornish-Bowden, H. B. F. Dixon, K. J. Laidler, I. H. Segel, J. Ricard, S. F. Velick and E. C. Webb), "Symbolism and terminology in enzyme kinetics, Recommendations 1981", *European Journal of Biochemistry* 128 (1982) 281–291; web version Section 6.4, <https://iubmb.qmul.ac.uk/kinetics/ek4t6.html> (if the inhibitor has no effect on the apparent specificity constant $k_A$ the inhibition is uncompetitive, Eq. (22) and the uncompetitive inhibition constant $K_{iu}$; the reasons the term non-competitive is discouraged).
