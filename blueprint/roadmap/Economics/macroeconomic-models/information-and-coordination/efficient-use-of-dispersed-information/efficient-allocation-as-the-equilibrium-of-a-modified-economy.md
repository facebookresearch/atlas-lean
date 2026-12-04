# Efficient allocation as the equilibrium of a modified economy

Consider a [quadratic economy with dispersed information](quadratic-economy-with-dispersed-information.md) $e$ with payoff $U$ and information
$(\sigma_x, \sigma_y, \mu, \sigma_\theta)$. Let $\kappa^*(\theta) = \kappa_0^* + \kappa_1^*\theta$ and $\alpha^* = 1 - W_{KK}/W_{\sigma\sigma}$ be as in
[efficient allocation under dispersed information](efficient-use-of-dispersed-information.md), with $W_{KK} = U_{kk} + 2U_{kK} + U_{KK}$ and
$W_{\sigma\sigma} = U_{kk} + U_{\sigma\sigma}$, and assume $\kappa_1^* \ne 0$. An economy $e'$ has the same information and a payoff $U'$ satisfying
the standing assumptions of the model page. Let $\mathcal U(e)$ be the set of such $U'$ for which $e'$ has an equilibrium equal to the efficient
allocation of $e$.

Then $U' \in \mathcal U(e)$ only if $-U'_{kK}/U'_{kk} = \alpha^*$ and the complete-information equilibrium of $e'$ equals $\kappa^*$.

*Proof.* The efficient allocation is linear,
$k^*(x, y) = \kappa_0^* + \kappa_1^*[(1 - \gamma^*)x + \gamma^*z]$ with $\gamma^* = \delta/(1 - \alpha^*(1 - \delta))$. An equilibrium of $e'$ equal to it is linear,
so it is the unique linear equilibrium $\kappa'_0 + \kappa'_1[(1 - \gamma')x + \gamma'z]$ of
[equilibrium use of dispersed information](equilibrium-use-of-dispersed-information.md), with $\gamma' = \delta/(1 - \alpha'(1 - \delta))$. Comparing the
coefficients of $x$, $z$ and the constant gives $\kappa'_0 = \kappa^*_0$, $\kappa'_1(1 - \gamma') = \kappa^*_1(1 - \gamma^*)$ and $\kappa'_1\gamma' = \kappa^*_1\gamma^*$.
Adding the last two gives $\kappa'_1 = \kappa^*_1 \ne 0$, hence $\gamma' = \gamma^*$. Since $\delta \in (0, 1)$, $\gamma$ is strictly increasing in $\alpha$ on
$(-\infty, 1)$, so $\alpha' = \alpha^*$. $\square$

The source states this as its Proposition 3, together with the claim that $\mathcal U(e)$ is nonempty, which is not stated here. This page adds the hypothesis $\kappa_1^* \ne 0$; if $\kappa_1^* = 0$, the efficient allocation is constant and every $\alpha'$ reproduces it. The proof is this page's own.

## Depends on

- [Efficient allocation under dispersed information](efficient-use-of-dispersed-information.md)
- [Equilibrium use of dispersed information](equilibrium-use-of-dispersed-information.md)

## Proof depends on

None.

## Sources

- G.-M. Angeletos and A. Pavan, "Efficient use of information and social value of information", *Econometrica* 75(4):1103–1142, 2007, <https://doi.org/10.1111/j.1468-0262.2007.00783.x>, Section 4, Proposition 3 (printed pp.1115–1116), and the Appendix, proof of Proposition 3 (printed pp.1134–1135).
