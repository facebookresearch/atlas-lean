# Directional dominance of a source monomial

**Lemma (pointwise form of Craciun, Nazarov and Pantea, §6.1, Lemma 6.1, p. 14).** Let $\mathcal R$ be the finite reaction set of a two-species $\kappa$-variable mass-action system. For each reaction $P\to P'\in\mathcal R$, its source and target complexes are $P,P'\in\mathbb Z_{\ge0}^2$, and its rate satisfies $\eta<\kappa_{P\to P'}(t)<1/\eta$ for every $t\ge0$ and some common $0<\eta<1$. Fix a reaction $P_0\to P'_0\in\mathcal R$ and a vector $v\in\mathbb R^2$ with $(P'_0-P_0)\cdot v>0$. Let $U$ be any subset of the source complexes not containing $P_0$.

For a positive concentration $c=(c_1,c_2)\in\mathbb R_{>0}^2$ and a complex $P=(p_1,p_2)$, write $c^P=c_1^{p_1}c_2^{p_2}$. There is a $\delta>0$ such that for every $t_0\ge0$ and every such $c$ satisfying $c^P<\delta c^{P_0}$ for all $P\in U$,

$$
\left(\kappa_{P_0\to P'_0}(t_0)c^{P_0}(P'_0-P_0)+\sum_{P\to P'\in\mathcal R,\ P\in U}\kappa_{P\to P'}(t_0)c^P(P'-P)\right)\cdot v>0.
$$

Section 6.1 assumes that the network is endotactic, but the proof of Lemma 6.1 uses neither endotacticity nor any trajectory property. It takes

$$
\delta=\frac{\eta^2\bigl((P'_0-P_0)\cdot v\bigr)}{\|v\|\displaystyle\sum_{P\to P'\in\mathcal R}\|P'-P\|},
$$

where $\|\cdot\|$ is the Euclidean norm. The positive dot product ensures that both $v$ and the selected reaction displacement are nonzero, so the denominator is positive. The lower rate bound controls the selected positive term, and the upper rate bound controls the possible opposing terms.

## Sources

- Gheorghe Craciun, Fedor Nazarov and Casian Pantea, *Persistence and permanence of mass-action and power-law dynamical systems*, arXiv:1010.3050v2 (2011), §2.2, Definition 2.6 (p. 4), and §6.1, Lemma 6.1 and its proof (p. 14). <https://arxiv.org/abs/1010.3050v2>
