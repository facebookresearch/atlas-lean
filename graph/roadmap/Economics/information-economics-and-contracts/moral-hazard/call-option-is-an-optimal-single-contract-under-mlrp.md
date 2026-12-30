# Under the monotone likelihood ratio property a call option is an optimal single contract

In the setting of [an optimal single contract pays only at an extreme likelihood ratio](optimal-single-contract-pays-at-an-extreme-likelihood-ratio.md) (multiplicative separability and the source's Assumption 1: a type distribution $\mu$ on the Borel sets of $\Theta$, continuity in $(e, \theta)$, probabilities at least $\underline p > 0$), a contract $w$ satisfies *free disposal* if the principal's net output is nondecreasing in output:

$$
w_i - w_{i-1} \ \le\ x_i - x_{i-1} \quad \text{for } i = 2, \dots, N .
$$

For a real $s \le x_N$, the *call option* with strike $s$ is the contract $w^{(s)}_i = \max(x_i - s, 0)$; it satisfies limited liability and free disposal, and it leaves the principal the *debt* payment $x_i - w^{(s)}_i = \min(x_i, s)$.

Assume the *monotone likelihood ratio property* of the source's Definition 2: written as in multiplicative separability, $p^\theta_{e_H,i} / p^\theta_{e_L,i}$ is nondecreasing in $i$ for all efforts $e_L, e_H$ and types $\theta$ with $I(e_H, \theta) < I(e_L, \theta)$.

**Theorem.** Under multiplicative separability and the monotone likelihood ratio property, there exists an optimal mechanism satisfying free disposal that gives the principal a single debt contract (equivalently, offers the agent a single call option $w^{(s)}$).

## Depends on

- [The screening model](screening-moral-hazard/screening-model.md)
- [Mechanisms with limited liability](screening-moral-hazard/mechanisms-with-limited-liability.md)
- [Mechanisms that offer a single contract](screening-moral-hazard/single-contract-mechanisms.md)
- [Multiplicative separability](screening-moral-hazard/multiplicative-separability.md)
- [An optimal single contract pays only at an extreme likelihood ratio](optimal-single-contract-pays-at-an-extreme-likelihood-ratio.md), for the type distribution, the induced probabilities $\bar p_i$ and the bound $\underline p$.

## Proof depends on

- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md), applied to $C$ (on an interval $[s_1, x_N]$ with $C(s_1) \ge C(w)$) and to $s \mapsto H(w^{(s)})$ on $[s_0, x_N]$, each after negating the function so that it increases from the left endpoint to the right.

## Sources

- D. Gottlieb and H. Moreira, "Simple contracts with adverse selection and moral hazard", *Theoretical Economics* 17(3) (2022), 1357–1401, <https://doi.org/10.3982/te2992>: Section 3 (free disposal (FD), debt contracts, Definition 2 and the equivalent form of MLRP derived in Appendix A), Theorem 2 and its proof in Appendix A. Read in the published version (open access, CC BY-NC 4.0).
