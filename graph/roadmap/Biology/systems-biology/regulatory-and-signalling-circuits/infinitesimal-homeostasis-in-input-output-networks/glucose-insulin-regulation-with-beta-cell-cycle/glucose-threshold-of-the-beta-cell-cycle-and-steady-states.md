# Glucose threshold of the β-cell cycle and steady states of the glucose–insulin system

**Model.** β-cells in phases $G_1$ (functioning mass), $S$ and $G_2/M$ obey

$$\dot G_1 = 2p_3\,G_2M - \big(p_1(1 + p_5G) + p_4\big)G_1, \qquad \dot S = p_1(1+p_5G)\,G_1 - p_2S, \qquad \dot{G_2M} = p_2S - p_3\,G_2M,$$

where $p_1(1+p_5G)$ is the glucose-dependent $G_1 \to S$ transition rate, $p_4$ the apoptosis rate and the factor $2$ counts the two daughters of a division. Blood glucose $G$ and insulin $I$ follow

$$\dot G = p_6 - (p_7 + p_8I)\,G, \qquad \dot I = \frac{p_9}{bv}\,X_1 - p_{10}I,$$

with net hepatic production $p_6$, glucose effectiveness $p_7$, insulin sensitivity $p_8$, blood volume $bv$, secretion of the releasable insulin pool $X_1$ at rate $p_9$ and insulin clearance $p_{10}$; $X_1$, a reserve pool $X_2$ and a provision factor $P$ complete an eight-dimensional system with all parameters positive:

$$\dot X_1 = \Bigl(\frac{kC^k\,\dot G}{G(C^k+G^k)} - u_1 - p_9\Bigr)X_1 + u_2X_2 + u_3\,G_1P, \qquad \dot X_2 = u_1X_1 - \Bigl(\frac{kG^{k-1}\,\dot G}{C^k+G^k} + u_2\Bigr)X_2 + u_4\,G_1P, \qquad \dot P = p_{11}\bigl(P_\infty(G) - P\bigr),$$

with $P_\infty(G) = G^h/(P_0^h + G^h)$, $D(G) = fG^h(1 + C^kG^{-k}) - p_9(P_0^h + G^h)$ and

$$u_1 = -\frac{p_9fC^{2k}G^{h-k}}{D(G)\,(C^k+G^k)}, \qquad u_2 = -\frac{p_9fC^kG^h}{D(G)\,(C^k+G^k)}, \qquad u_3 = \frac{fp_{12}G^k}{C^k+G^k}, \qquad u_4 = \frac{fp_{12}C^k}{C^k+G^k},$$

where $f$ is a proportionality factor, $p_{12}$ the amount of insulin per β-cell, $C$ and $k$ the Michaelis constant and Hill coefficient of the insulin-packet distribution, and $P_0$ and $h$ those of insulin provision.

**Proposition.**

1. *(Positivity.)* Solutions with positive initial data stay positive while $D(G) < 0$, that is while $fG^h(1 + C^kG^{-k}) < p_9(P_0^h + G^h)$ (for all $G > 0$ with the source's Table 1), since each right-hand side is then positive when its own variable is set to zero and the others are positive. The source states positivity for all non-negative parameters; where $D(G) > 0$ the rates $u_1$ and $u_2$ are negative and $X_1$ or $X_2$ can become negative, and where $D(G) = 0$ they are undefined.
2. *(Glucose threshold.)* The cell-cycle subsystem has a non-trivial equilibrium only if $p_4 = p_1(1+p_5G)$, i.e. at

    $$\hat G = \frac{p_4 - p_1}{p_1p_5};$$

    for a glucose value $G_t$, the apoptosis rate exceeds the $G_1 \to S$ transition rate, $p_4 > p_1(1 + p_5G_t)$, if and only if $G_t < \hat G$, and $p_4 < p_1(1 + p_5G_t)$ if and only if $G_t > \hat G$.

3. *(Steady states.)* If $p_4 > p_1$, $p_7\hat G < p_6$ and $D(G) \ne 0$ at $G = \hat G$ and at $G = p_6/p_7$, the full system has exactly two equilibria with non-negative cell numbers: the trivial state $F_1^* = (0,0,0,\,p_6/p_7,\,0,0,0,\,P_\infty(p_6/p_7))$ without β-cells, which is unstable because $p_6/p_7 > \hat G$, and a non-trivial state $F_2^*$ with

    $$G^* = \hat G, \qquad I^* = \frac{p_6 - p_7G^*}{p_8G^*}, \qquad X_1^* = \frac{bv\,p_{10}I^*}{p_9}, \qquad S^* = \frac{p_4}{p_2}G_1^*, \qquad G_2M^* = \frac{p_4}{p_3}G_1^*,$$

    which is stable for the parameter values of the source's Table 1 ($p_7\hat G < p_6$ makes $I^* > 0$).

## Expansion

At an equilibrium, $G_2M = p_2S/p_3 = p_1(1+p_5G)G_1/p_3$, and substituting into $\dot G_1 = 0$ gives $\big(p_1(1+p_5G) - p_4\big)G_1 = 0$: either there are no cells or the glucose level equals $\hat G$. The β-cell mass thus acts as integral control on glucose: any persistent deviation of $G$ from $\hat G$ changes the mass, which changes insulin secretion until glucose returns to the threshold, while the insulin and storage equations then determine $I^*$, $X_1^*$, $G_1^*$ and $P^*$. Without β-cells, glucose settles at $p_6/p_7$, above the threshold for physiological parameters, so the empty state is unstable. Item 2 compares rates only; it does not say that the functioning mass $G_1$ falls or rises at every instant, since $\dot G_1$ also depends on the cells already in $G_2/M$: with $S(0) = G_2M(0) = 0$ and $G(0) > \hat G$, $\dot G_1(0) = -\big(p_1(1+p_5G(0)) + p_4\big)G_1(0) < 0$.

## Sources

- M. Gallenberger, W. zu Castell, B. A. Hense, C. Kuttler, "Dynamics of glucose and insulin concentration connected to the β-cell cycle: model development and analysis", Theoretical Biology and Medical Modelling 9 (2012) 46, Mathematical model, Eqs (1)–(3) and (9), Corollary 1 (Eq (10)), steady states Eqs (11)–(16) and the stability analysis, <https://doi.org/10.1186/1742-4682-9-46>, PMCID PMC3585463.
