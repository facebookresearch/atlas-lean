# Meyer-Lowry Integrated Copolymerization Equation

Integrating the Mayo–Lewis composition drift of a binary copolymerization in closed form gives total monomer conversion as an explicit product of powers of the current and initial feed compositions, determined by the two reactivity ratios.

Setting. Use the terminal model and the Skeist drift relation $M\, df_1 = (F_1 - f_1)\, dM$ of [Mayo–Lewis Copolymer Composition Equation with Skeist Drift](mayo-lewis-copolymer-composition.md), where $M$ is the total monomer concentration with initial value $M_0 > 0$, $f_1 \in (0,1)$ is the feed mole fraction of $M_1$ with initial value $f_1^0$, $f_2 = 1 - f_1$, $f_2^0 = 1 - f_1^0$, and $F_1(f_1) = (r_1 f_1^2 + f_1 f_2)/(r_1 f_1^2 + 2f_1f_2 + r_2 f_2^2)$. Assume $r_1, r_2 \ge 0$, $r_1 \ne 1$, $r_2 \ne 1$ and $r_1 + r_2 \ne 2$, and set

$$
a = \frac{r_2}{1 - r_2}, \qquad b = \frac{r_1}{1 - r_1}, \qquad c = \frac{1 - r_1 r_2}{(1 - r_1)(1 - r_2)}, \qquad d = \frac{1 - r_2}{2 - r_1 - r_2} .
$$

Let $J \subseteq (0,1)$ be the open interval containing $f_1^0$ whose closure contains no zero of $F_1(f) - f$ in $(0,1)$ other than possibly its endpoints, that is, $J = (0,1)$ if $d \notin (0,1)$ and otherwise $J$ is whichever of $(0,d)$ and $(d,1)$ contains $f_1^0$.

Theorem. For $f_1^0 \in (0,1) \setminus \{d\}$ and every $f_1 \in J$, the conversion at which the feed composition reaches $f_1$ is

$$
1 - \frac{M}{M_0} = 1 - \Bigl(\frac{f_1}{f_1^0}\Bigr)^{a}\Bigl(\frac{f_2}{f_2^0}\Bigr)^{b}\Bigl(\frac{f_1^0 - d}{f_1 - d}\Bigr)^{c},
$$

where the last base is positive because $f_1$ and $f_1^0$ lie on the same side of $d$.

## Context

The Meyer–Lowry equation turns the differential copolymer equation into an algebraic relation used to predict composition drift in batch copolymerization and to estimate reactivity ratios from high-conversion data.

## Depends on

- [Mayo–Lewis Copolymer Composition Equation with Skeist Drift](mayo-lewis-copolymer-composition.md)

## Proof depends on

- [Mayo–Lewis Copolymer Composition Equation with Skeist Drift](mayo-lewis-copolymer-composition.md)

## Expansion

From the Skeist relation, $\log(M/M_0) = \int_{f_1^0}^{f_1} df/(F_1(f) - f)$, valid on $J$ where the integrand is continuous. A direct computation gives $F_1(f) - f = f(1-f)(r_1 + r_2 - 2)(f - d)/D(f)$ with $D(f) = r_1 f^2 + 2f(1-f) + r_2(1-f)^2 > 0$ on $(0,1)$. Partial fractions then give $1/(F_1(f) - f) = a/f - b/(1-f) - c/(f - d)$, where matching the residue at $f = d$ reduces to the polynomial identity $r_1(1-r_2)^2 + 2(1-r_1)(1-r_2) + r_2(1-r_1)^2 = (1 - r_1 r_2)(2 - r_1 - r_2)$. Integrating term by term and exponentiating yields the formula. Prerequisites are rational-function partial fractions, the fundamental theorem of calculus for logarithms on intervals avoiding singularities, and the Skeist drift relation from the linked page.

## Sources

- V. E. Meyer and G. G. Lowry, Integral and differential binary copolymerization equations, J. Polym. Sci. A 3 (1965), 2843-2851. [doi:10.1002/pol.1965.100030811](https://doi.org/10.1002/pol.1965.100030811)
