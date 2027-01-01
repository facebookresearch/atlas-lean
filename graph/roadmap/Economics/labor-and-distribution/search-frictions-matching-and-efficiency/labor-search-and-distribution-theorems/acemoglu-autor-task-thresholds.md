# Acemoglu-Autor task thresholds and polarization

With three skill groups and a continuum of tasks ordered by comparative advantage, equilibrium allocates tasks through two thresholds, and machines displacing middle-skill tasks lower the middle wage relative to both low and high wages.

**Setting.** Tasks $i\in[0,1]$ combine into $Y=\exp\int_0^1\ln y(i)\,di$, with $y(i)=A_L\alpha_L(i)l(i)+A_M\alpha_M(i)m(i)+A_H\alpha_H(i)h(i)$. Supplies $L,M,H>0$ are inelastic, $A_L,A_M,A_H>0$, the $\alpha$ functions are continuous and positive, and $\alpha_L/\alpha_M$ and $\alpha_M/\alpha_H$ are strictly decreasing.

**Theorem (Acemoglu and Autor 2011).** There is a unique equilibrium, with thresholds $0<I_L<I_H<1$ such that low skill performs $[0,I_L)$, medium skill $(I_L,I_H)$ and high skill $(I_H,1]$, determined by

$$
\frac{A_M\alpha_M(I_L)M}{I_H-I_L}=\frac{A_L\alpha_L(I_L)L}{I_L},\qquad \frac{A_H\alpha_H(I_H)H}{1-I_H}=\frac{A_M\alpha_M(I_H)M}{I_H-I_L},
$$

with $w_LL=I_LY$, $w_MM=(I_H-I_L)Y$ and $w_HH=(1-I_H)Y$. If machines take over a closed interval of tasks of positive length strictly inside $(I_L,I_H)$ at a cost below medium-skill cost, and are used on all of it after the change, then $w_H/w_M$ and $w_L/w_M$ both rise.

## Expansion

- Equal expenditure across tasks under the Cobb-Douglas aggregator gives the wage bill shares.
- Comparative advantage implies the threshold structure; indifference at each threshold gives the two equations.
- By the first equation the middle width $I_H-I_L$ is a strictly increasing function of $I_L$, by the second a strictly decreasing function of $I_H$. So as the width grows from zero, $I_L$ rises from $0$ and $I_H$ falls from $1$, and exactly one width equals $I_H-I_L$. This gives existence and uniqueness of $(I_L,I_H)$.
- Removing an interval of positive length from medium-skill tasks shifts both thresholds outward, $I_L$ down and $I_H$ up, and compresses the medium wage bill share relative to the others.

## Depends on

- [Assignment economy of worker skills to jobs](skill-job-assignment-economy.md)

## Proof depends on

None.

## Sources

- [Acemoglu and Autor (2011), Skills, Tasks and Technologies: Implications for Employment and Earnings, Handbook of Labor Economics 4B, 1043-1171](https://doi.org/10.1016/s0169-7218(11)02410-5)
