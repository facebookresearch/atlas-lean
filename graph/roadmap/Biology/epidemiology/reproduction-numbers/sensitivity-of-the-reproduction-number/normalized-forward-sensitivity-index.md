# Normalized forward sensitivity index

**Setting.** Parameters are real numbers, and a quantity $Q$ is a real function of one real parameter $\theta$, or of a family $\theta = (\theta_k)_{k \in \iota}$ of parameters. "Differentiable at $\theta$" means differentiable at that single point. As in Lean, the derivative of a function at a point where it is not differentiable is taken to be $0$ and $x/0 = 0$; every statement below assumes positivity and differentiability where it differentiates, so neither convention enters.

**Definition.** The normalized forward sensitivity index (elasticity) of $Q$ at $\theta$ is $\theta$ times the logarithmic derivative of $Q$ at $\theta$,

$$\Upsilon^Q_\theta = \theta\,\frac{Q'(\theta)}{Q(\theta)}.$$

For a quantity $Q$ of a family $\theta = (\theta_k)_{k \in \iota}$ of parameters, its index in the coordinate $k$ is the index at $\theta_k$ of the function $t \mapsto Q(\theta \text{ with } \theta_k \text{ replaced by } t)$, all other parameters held fixed. A *power product* of the parameters in a finite set $s \subseteq \iota$ is $P(\theta) = c \prod_{k \in s} \theta_k^{\,p_k}$ with a real coefficient $c$ that does not depend on the parameters and real exponents $p_k$, so a power product of positive parameters is positive only when its coefficient is.

**Theorem.** The following hold.

1. *(Definition and first-order response.)* If $\theta > 0$, $Q(\theta) > 0$ and $Q$ is differentiable at $\theta$, then

    $$\Upsilon^Q_\theta = \frac{Q'(\theta)\,\theta}{Q(\theta)} = \frac{d}{du}\log Q(e^u)\Big|_{u = \log\theta},$$

    and $\dfrac{Q(\theta(1+\varepsilon)) - Q(\theta)}{Q(\theta)} - \Upsilon^Q_\theta\,\varepsilon = o(\varepsilon)$ as $\varepsilon \to 0$: to first order, a relative increase $\varepsilon$ of $\theta$ changes $Q$ by the relative amount $\Upsilon^Q_\theta\,\varepsilon$.
2. *(Products of powers.)* If $\theta_k > 0$ for $k \in s$ and $P(\theta) > 0$ for the power product $P$ above, then the index of $P$ in the coordinate $k$ is $p_k$ for every $k \in s$.
3. *(Products.)* If $\theta > 0$, $Q_1(\theta), Q_2(\theta) > 0$ and both are differentiable at $\theta$, then $\Upsilon^{Q_1 Q_2}_\theta = \Upsilon^{Q_1}_\theta + \Upsilon^{Q_2}_\theta$.
4. *(Real powers.)* If $\theta > 0$, $Q(\theta) > 0$, $Q$ is differentiable at $\theta$ and $p$ is real, then $\Upsilon^{Q^p}_\theta = p\,\Upsilon^{Q}_\theta$.
5. *(Sums.)* Under the hypotheses of 3, $\Upsilon^{Q_1 + Q_2}_\theta = \dfrac{Q_1(\theta)}{Q_1(\theta) + Q_2(\theta)}\,\Upsilon^{Q_1}_\theta + \dfrac{Q_2(\theta)}{Q_1(\theta) + Q_2(\theta)}\,\Upsilon^{Q_2}_\theta$.
6. *(Maxima.)* If $\theta > 0$, $Q_1(\theta) > 0$, $Q_1$ is differentiable at $\theta$ and $Q_2(t) < Q_1(t)$ for all $t$ in a neighbourhood of $\theta$, then $\Upsilon^{\max\{Q_1, Q_2\}}_\theta = \Upsilon^{Q_1}_\theta$; no differentiability of $Q_2$ is assumed.
7. *(Units.)* If $\theta > 0$, $Q(\theta) > 0$, $Q$ is differentiable at $\theta$ and $a, b > 0$, then the index of $t \mapsto b\,Q(t/a)$ at $a\theta$ equals $\Upsilon^Q_\theta$: the index does not depend on the units of the parameter or of the quantity.
8. *(Dimensionless groups.)* If $\theta_k > 0$ for $k \in s$, $P(\theta) > 0$, $F(P(\theta)) > 0$ and $F$ is differentiable at $P(\theta)$, then for every $k \in s$ the index of $\theta \mapsto F(P(\theta))$ in the coordinate $k$ is $p_k\,\Upsilon^{F}_{P(\theta)}$: when a quantity depends on the parameters only through a power product, the indices of the parameters in it are proportional to their exponents, with the common factor $\Upsilon^{F}_{P(\theta)}$.

## Remarks

The source's claims beyond the statement above.

- Agusto and ELmojtaba, Section 2: "and hence $R_0 = \max\{R_m, R_l\}$, where $R_m, R_l$ are the reproduction numbers of malaria and leishmaniasis, respectively."
- Agusto and ELmojtaba, Section 2, Theorem 2.2: "If the bifurcation quantity $a$ is positive, then the system (1) undergoes a backward bifurcation which occurs at $R_0 = 1$. (i.e. $R_0 < 1$ is not sufficient for the eradication of the diseases.)"
- Agusto and ELmojtaba, Section 3: "Following [13, 14] we used the normalized forward sensitivity index also called elasticity, as it is the backbone of nearly all other sensitivity analysis techniques [15] and are computationally efficient [14]."
- Agusto and ELmojtaba, Section 3, after Table 4: "It is very clear from Table 4, $a_m$ and $a_l$, the biting rate has the highest sensitivity index (s index = 1), which indicates that any increase (decrease) by $k$ % in $a_m$ or $a_l$ will be followed by an immediate increase (decrease) by $k$ % in $R'$. The immediate conclusion is that at the disease-free equilibrium the most effective control strategy is the vector control. The second highest sensitivity index (s index = 0.5) is associated with $b_m$, $b_l$, $c_m$ and $c_l$, the progression rate of the malaria and leishmaniasis in hosts and vectors, respectively."
- Agusto and ELmojtaba, Section 3, after Table 4: "Death rate of vectors has a sensitivity index of −0.5 which suggests that any increase by $k$ % in $\mu_{v_m}$ or $\mu_{v_l}$ will be accompanied by a decrease of $k/2$ % in $R_0$, and vice versa, which supports our claim that vector control is the most effective control strategy."
- Din, Li, Khan and Zaman, Section 5.1: "To find these indices, we use the formula $Z_\Pi = \frac{\Pi}{R_0}\frac{\partial R_0}{\partial \Pi}$, which was used by many authors". Their Eq. (20), at the parameter values given there, prints "$Z_\gamma = \frac{\gamma}{R_0}\frac{\partial R_0}{\partial \gamma} = \dots = 1$" and "$Z_\eta = \frac{\eta}{R_0}\frac{\partial R_0}{\partial \eta} = \dots = -0.7509$".

## Sources

- F. B. Agusto and I. M. ELmojtaba, "Optimal control and cost-effective analysis of malaria/visceral leishmaniasis co-infection", PLoS ONE 12 (2017), e0171102, Section 2 (including Theorem 2.2) and Section 3, Eq. (2) and Table 4, <https://doi.org/10.1371/journal.pone.0171102>, PMCID: PMC5293207.
- N. Chitnis, J. M. Hyman and J. M. Cushing, "Determining important parameters in the spread of malaria through the sensitivity analysis of a mathematical model", Bulletin of Mathematical Biology 70 (2008), 1272–1296, <https://doi.org/10.1007/s11538-008-9299-0> (not read).
- A. Din, Y. Li, T. Khan, G. Zaman, "Mathematical analysis of spread and control of the novel corona virus (COVID-19) in China", Chaos, Solitons & Fractals 141 (2020) 110286, Section 5.1, <https://doi.org/10.1016/j.chaos.2020.110286> (PMC7510499), which applies the same index to the basic reproductive number.
