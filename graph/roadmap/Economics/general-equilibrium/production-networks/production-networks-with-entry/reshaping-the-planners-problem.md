# Reshaping the planner's problem

In the [production network with entry and its efficient allocation](production-network-with-entry-and-efficient-allocation.md), fix shape parameters $a_j > 0$ and $b_{ij}$ with $a_i + b_{ij} \ge 0$. The *reshaped problem* $\mathcal R$ maximizes

$$V_{\mathcal R}(\theta) = Q\bigl(q^{\mathcal R}(\theta)\bigr)\Bigl(1 - \sum_j\theta_jf_j\Bigr)$$

over $\theta \in [0, 1]^n$. Here $q^{\mathcal R}(\theta)$ is a chosen solution of

$$q_j = z_j\theta_j^{a_j}A\Bigl(\sum_i\Omega_{ij}\bigl(\theta_i^{b_{ij}}q_i\bigr)^{\varepsilon_j-1}\Bigr)^{\frac{\alpha_j}{\varepsilon_j-1}},$$

with the convention that $\theta_i^{b_{ij}}q_i = 0$ when $\theta_i = 0$. At every $\theta \in \{0, 1\}^n$, the chosen solution is the one singled out in [efficient allocation with a fixed operating set](efficient-allocation-with-a-fixed-operating-set.md). The original problem $\mathcal P$ maximizes $V_{\mathcal P}(\theta) = Q(q(\theta))(1 - \sum_j\theta_jf_j)$ over $\theta \in \{0, 1\}^n$, with $q(\theta)$ from that page.

**Theorem.** If $\theta^* \in \{0, 1\}^n$ maximizes $V_{\mathcal R}$ over $[0, 1]^n$, then $\theta^*$ maximizes $V_{\mathcal P}$ over $\{0, 1\}^n$.

**Proof.** Let $\theta \in \{0, 1\}^n$.

- *The two systems coincide.* For every $j$, $\theta_j^{a_j} = \theta_j$, since $a_j > 0$. For every $i$:
    - if $\theta_i = 1$, then $\theta_i^{b_{ij}}q_i = q_i$;
    - if $\theta_i = 0$, the convention gives $0$. In the original system $q_i = 0$ for a non-operating firm, because the factor $\theta_i = 0$ multiplies its right side, so the term $\Omega_{ij}q_i^{\varepsilon_j-1}$ vanishes too.

    Hence the two systems coincide at $\theta$, the chosen solutions agree, $q^{\mathcal R}(\theta) = q(\theta)$, and $V_{\mathcal R}(\theta) = V_{\mathcal P}(\theta)$.

- *Comparison.* Since $\{0, 1\}^n \subseteq [0, 1]^n$, for every $\theta \in \{0, 1\}^n$,

    $$V_{\mathcal P}(\theta^*) = V_{\mathcal R}(\theta^*) \ge V_{\mathcal R}(\theta) = V_{\mathcal P}(\theta). \qquad ∎$$

By part 2 of [efficient allocation with a fixed operating set](efficient-allocation-with-a-fixed-operating-set.md), $V_{\mathcal P}(\theta)$ is GDP in the efficient allocation with operating set $\theta$, so $\theta^*$ is an efficient operating set.

## Depends on

- [Production network with entry and its efficient allocation](production-network-with-entry-and-efficient-allocation.md)
- [Efficient allocation with a fixed operating set](efficient-allocation-with-a-fixed-operating-set.md)

## Proof depends on

None.

## Sources

- M. Taschereau-Dumouchel, "Cascades and fluctuations in an economy with an endogenous production network", *Review of Economic Studies* 93(2):1354–1392, 2026, <https://doi.org/10.1093/restud/rdaf036>: Section 3.2.1, Figure 2, equation (9), footnote 9 and Proposition 1. Page 1362.
