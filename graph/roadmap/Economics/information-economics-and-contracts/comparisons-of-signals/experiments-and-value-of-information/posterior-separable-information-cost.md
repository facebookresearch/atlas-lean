# Posterior-separable information cost

A posterior-separable cost charges for an experiment the expected increase, from prior to posterior, of a convex function of beliefs; mutual information is the case of negative Shannon entropy.

**Setting.** A finite state set $\Theta$, a prior $p$ in the interior of $\Delta(\Theta)$, and an experiment represented by its distribution of posteriors $\tau\in\Delta(\Delta(\Theta))$ with $\int q\,\tau(dq)=p$.

**Definition (posterior-separable cost).** For a convex continuous $\phi:\Delta(\Theta)\to\mathbb R$,

$$
C_\phi(\tau)=\int_{\Delta(\Theta)}\phi(q)\,\tau(dq)-\phi(p).
$$

**Conventions.** Equivalently $C_\phi$ is the expected reduction of the concave uncertainty measure $H=-\phi$. By Jensen's inequality $C_\phi\ge 0$, with equality for the uninformative experiment, and $C_\phi$ is monotone in the Blackwell order. With $\phi(q)=\sum_\theta q_\theta\log q_\theta$ (and $0\log 0=0$),

$$
C_\phi(\tau)=I(\theta;s),
$$

the mutual information between state and signal.

## Depends on

- [Signal on a finite state space](../signal.md)

## Proof depends on

None.

## Sources

- [Frankel, A. and Kamenica, E. (2019). Quantifying Information and Uncertainty. American Economic Review 109](https://doi.org/10.1257/aer.20181897)
- [Zhong, W. (2022). Optimal Dynamic Information Acquisition. Econometrica 90, 1537–1582](https://doi.org/10.3982/ecta17787)
- Comparison-of-experiments background: [Lehmann, E. L. (1988). Comparing Location Experiments. The Annals of Statistics 16, 521–533](https://doi.org/10.1214/aos/1176350818)
