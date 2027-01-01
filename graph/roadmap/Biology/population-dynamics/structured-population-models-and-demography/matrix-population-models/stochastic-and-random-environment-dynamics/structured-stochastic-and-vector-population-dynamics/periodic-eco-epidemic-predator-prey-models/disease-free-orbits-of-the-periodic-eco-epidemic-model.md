# Disease-free periodic orbits of the periodic eco-epidemic model

Consider the system

$$S' = \Lambda(t) - \beta(t) S I - \mu(t) S, \qquad I' = \beta(t) S I - c(t) I - \eta(t) Y I, \qquad Y' = Y\big(r(t) - b(t) Y + k(t)\eta(t) I\big),$$

where $\Lambda,\beta,\mu,c,\eta,k,b$ are $\omega$-periodic, nonnegative and continuous, $r$ is $\omega$-periodic and continuous, and $\overline\Lambda,\overline\mu,\overline r,\overline b>0$ for the period averages $\overline f$. Let $s_0$ the [periodic solution of $s'=\Lambda-\mu s$](linear-periodic-supply-and-loss-equation.md) and $y_0$ the [positive periodic solution of $y'=y(r-by)$](periodic-logistic-equation-with-variable-self-limitation.md), and consider solutions with $S(0),I(0),Y(0)\ge0$ on their intervals of existence.

1. A solution with $I(t_1)=0$ at one time has $I\equiv0$, and a solution with $Y(t_1)=0$ at one time has $Y\equiv0$.
2. The $\omega$-periodic solutions with $I\equiv0$ are exactly $\mathcal O_1=(s_0,0,0)$ and $\mathcal O_2=(s_0,0,y_0)$.
3. A solution with $I(0)=0$ exists for all $t\ge0$. If moreover $Y(0)>0$, it satisfies $(S,I,Y)(t)-\mathcal O_2(t)\to0$, and if $Y(0)=0$, it satisfies $(S,I,Y)(t)-\mathcal O_1(t)\to0$, as $t\to\infty$.

For the [periodic eco-epidemic model with disease in the prey](endemic-periodic-orbit-of-a-periodic-eco-epidemic-model-with-disease-in-the-prey.md) these are items 1 and 3 of its theorem, with item 1 read for the orbits with $I\equiv0$.

## Depends on

- [The linear periodic equation with supply and loss](linear-periodic-supply-and-loss-equation.md)
- [The periodic logistic equation with variable self-limitation](periodic-logistic-equation-with-variable-self-limitation.md)

## Proof depends on

None.

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- César M. Silva, "Existence of periodic solutions for periodic eco-epidemic models with disease in the prey", Journal of Mathematical Analysis and Applications 453 (2017), 383–397, <https://doi.org/10.1016/j.jmaa.2017.03.074>, as background.
- The statement in this form and its proof are derived here.
