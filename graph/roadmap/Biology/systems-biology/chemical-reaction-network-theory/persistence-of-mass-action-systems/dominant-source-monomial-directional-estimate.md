# Dominant source-monomial directional estimate

Fix a two-species [$\kappa$-variable mass-action system](kappa-variable-mass-action-system.md) with reaction set $\mathcal R$. Write $\operatorname{SC}(\mathcal R)=\{P\mid P\to P'\in\mathcal R\text{ for some }P'\}$ for its source complexes, and use the concentration monomial $c^P$ from the mass-action definition.

Let $P_0\to P'_0\in\mathcal R$, let $v\in\mathbb R^2$ satisfy

$$
(P'_0-P_0)\cdot v>0,
$$

and let $\mathcal U\subseteq\operatorname{SC}(\mathcal R)\setminus\{P_0\}$. There exists $\delta>0$ such that, for any $t_0\geq0$ with $c(t_0)\in\mathbb R_{>0}^2$, if

$$
c(t_0)^P<\delta c(t_0)^{P_0}
\quad\text{for every }P\in\mathcal U,
$$

then

$$
\left(
\kappa_{P_0\to P'_0}(t_0)(P'_0-P_0)c(t_0)^{P_0}
+\sum_{\substack{P\to P'\in\mathcal R\\P\in\mathcal U}}
\kappa_{P\to P'}(t_0)(P'-P)c(t_0)^P
\right)\cdot v>0.
$$

The set $\mathcal U$ may be empty, in which case its monomial condition is vacuous and the displayed sum is empty. The hypothesis on $v$ excludes $v=0$ and a zero selected reaction vector. The conclusion concerns the displayed selected reaction and sum, rather than any reactions with other sources.

## Depends on

- [$\kappa$-variable mass-action system](kappa-variable-mass-action-system.md)
- [Mass-action vector field](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)
- [Chemical reaction network](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md)

## Proof depends on

- The source's Lemma 6.1 proof: its choice of $\delta$, the rate bounds $\eta<\kappa_{P\to P'}(t)<1/\eta$, and its scalar-product norm estimate.
- [Cauchy–Schwarz inequality](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

G. Craciun, F. Nazarov and C. Pantea, *Persistence and permanence of mass-action and power-law dynamical systems*, SIAM J. Appl. Math. 73 (2013), 305–329, DOI [10.1137/100812355](https://doi.org/10.1137/100812355). Locators refer to the [arXiv copy](https://arxiv.org/abs/1010.3050).

Section 6.1, Lemma 6.1 and its proof, PDF p. 14:

> Let $P_0\to P'_0\in {\cal R}$ and let $\bf{v}$ be a vector such that $(P'_0-P_0)\cdot {\bf v}>0.$ Also let ${\cal U}\subseteq {\cal{SC}}({\cal R})\backslash \{P_0\}.$
