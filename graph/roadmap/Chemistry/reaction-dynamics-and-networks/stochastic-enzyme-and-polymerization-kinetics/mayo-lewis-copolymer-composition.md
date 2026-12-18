# Mayo–Lewis Copolymer Composition Equation with Skeist Drift

Under the terminal-unit model with quasi-steady radical populations, a binary copolymer forms with an instantaneous composition fixed by the monomer feed and two reactivity ratios; integrating the resulting feed drift (Skeist) expresses conversion as a function of feed composition.

Model. Monomers $M_1, M_2$ with concentrations $[M_1], [M_2] > 0$ polymerize by radical chains whose reactivity depends only on the terminal unit: a chain ending in $M_i$ adds $M_k$ with rate constant $k_{ik} > 0$ for $i,k \in \{1,2\}$. Let $[M_1^\bullet], [M_2^\bullet] > 0$ be the radical concentrations, so that

$$
-\frac{d[M_1]}{dt} = k_{11}[M_1^\bullet][M_1] + k_{21}[M_2^\bullet][M_1], \qquad -\frac{d[M_2]}{dt} = k_{12}[M_1^\bullet][M_2] + k_{22}[M_2^\bullet][M_2],
$$

and assume the cross-propagation steady state $k_{12}[M_1^\bullet][M_2] = k_{21}[M_2^\bullet][M_1]$. Define the reactivity ratios $r_1 = k_{11}/k_{12}$ and $r_2 = k_{22}/k_{21}$, the feed mole fraction $f_1 = [M_1]/([M_1] + [M_2]) \in (0,1)$, $f_2 = 1 - f_1$, and the instantaneous copolymer mole fraction $F_1 = d[M_1]/(d[M_1] + d[M_2])$.

Theorem (Mayo–Lewis). Under these hypotheses

$$
\frac{d[M_1]}{d[M_2]} = \frac{[M_1]\,\bigl(r_1[M_1] + [M_2]\bigr)}{[M_2]\,\bigl([M_1] + r_2[M_2]\bigr)}, \qquad F_1 = \frac{r_1 f_1^2 + f_1 f_2}{r_1 f_1^2 + 2 f_1 f_2 + r_2 f_2^2} .
$$

The composition is azeotropic ($F_1 = f_1$) at an interior feed $f_1 \in (0,1)$ if and only if either $r_1 = r_2 = 1$ (every feed is azeotropic) or $(1 - r_1)(1 - r_2) > 0$, in which case the unique azeotrope is

$$
f_1^{\mathrm{az}} = \frac{1 - r_2}{2 - r_1 - r_2},
$$

the typical case being $r_1, r_2 < 1$.

Theorem (Skeist drift). Let $M = [M_1] + [M_2]$ be the total monomer, decreasing from $M_0$ as polymerization proceeds, and suppose the feed fraction $f_1$ evolves from $f_1^0$ through an interval $J \subseteq (0,1)$ on which $F_1(f) \ne f$. Then $M\, df_1 = (F_1 - f_1)\, dM$, and the conversion at which the feed reaches $f_1 \in J$ is

$$
1 - \frac{M}{M_0} = 1 - \exp\Bigl(\int_{f_1^0}^{f_1} \frac{df}{F_1(f) - f}\Bigr) .
$$

## Context

The copolymer equation is the foundation of quantitative copolymerization, used to measure reactivity ratios, predict alternating, random or blocky tendencies, and control composition drift in batch reactors.

## Depends on

None.

## Proof depends on

None.

## Expansion

Dividing the two consumption rates and eliminating $[M_2^\bullet]$ with the steady-state relation gives the ratio $d[M_1]/d[M_2]$; dividing numerator and denominator by $([M_1] + [M_2])^2$ gives the $F_1$ form. The azeotrope condition reduces, after cancelling $f_1 f_2 \ne 0$, to the linear equation $(r_1 + r_2 - 2) f_1 = r_2 - 1$, whose solution lies in $(0,1)$ exactly when $1 - r_1$ and $1 - r_2$ are nonzero with the same sign. For the drift, conservation of $M_1$ gives $d(M f_1) = F_1\, dM$, hence $M\, df_1 = (F_1 - f_1)\, dM$; separating variables on $J$, where the integrand is continuous and nonvanishing, integrates to the stated formula. Prerequisites are elementary rational-function algebra, the steady-state reduction as a hypothesis, and separation of variables for a scalar ODE with continuous nonvanishing right-hand side.

## Sources

- F. R. Mayo and F. M. Lewis, Copolymerization. I. A basis for comparing the behavior of monomers in copolymerization; the copolymerization of styrene and methyl methacrylate, J. Am. Chem. Soc. 66 (1944) 1594–1601. [doi:10.1021/ja01237a052](https://doi.org/10.1021/ja01237a052)
- I. Skeist, Copolymerization: the composition distribution curve, J. Am. Chem. Soc. 68 (1946) 1781–1784. [doi:10.1021/ja01213a031](https://doi.org/10.1021/ja01213a031)
