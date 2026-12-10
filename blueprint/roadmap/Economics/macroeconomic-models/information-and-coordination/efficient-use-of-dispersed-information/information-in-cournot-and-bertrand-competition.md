# Information in Cournot and Bertrand competition

Two industry games, read as [quadratic economies with dispersed information](quadratic-economy-with-dispersed-information.md), with welfare
identified with expected total profits. $\kappa$, $\kappa^*$, $\alpha$, $\alpha^*$ and $\varphi$ are as in
[social value of information when the complete-information equilibrium is inefficient](social-value-of-information-when-complete-information-equilibrium-is-inefficient.md).

1. *Cournot.* Firms face inverse demand $p = a_0 + a_1\theta - a_2q - a_3Q$ and cost $c_1q + c_2q^2$, with all coefficients positive. Here $k = q$ and $K = Q$, and

    $$U = (a_0 - c_1 + a_1\theta - a_3K)k - mk^2,\qquad m = a_2 + c_2 .$$

    Then $\alpha^* = 2\alpha < \alpha < 0$ and $\varphi < 0$.

    - If $\alpha > -1$, expected profits strictly increase with accuracy for all $(\sigma, \delta)$.
    - For $-2 < \alpha < 0$, expected profits strictly decrease with commonality for all $(\sigma, \delta)$.

2. *Bertrand.* Firms face demand $q = b_0 + b_1\theta' - b_2p + b_3P$ with $0 < b_3 < b_2$ and cost $c_1q + c_2q^2$. Normalize $b_2 = 1$, and set $k = p - c_1$,
    $K = P - c_1$, $b = b_3 \in (0, 1)$, $c = c_2 > 0$, and let $\theta$ be the affine transform of $\theta'$ that absorbs the constants. Then

    $$U = (\theta - k + bK)k - c(\theta - k + bK)^2,$$

    with $\alpha^* > \alpha > 0$ and $\varphi > 0$.

    Expected profits increase with accuracy and with commonality for all $(\sigma, \delta)$, hence with the precision of public information.

The source states these settings in Section 6.5 with its Corollaries 10 and 11. Its statements on the precisions of private and public information in Cournot, and of private information in Bertrand, are not stated here. The page assumes $\alpha > -1$ in the accuracy clause and $\alpha > -2$ in the commonality clause; the source prints $\varphi = \alpha/[2(1-\alpha)]$ and states that total profits increase with accuracy and decrease with commonality without these restrictions.

## Depends on

- [Social value of information when the complete-information equilibrium is inefficient](social-value-of-information-when-complete-information-equilibrium-is-inefficient.md)

## Proof depends on

None.

## Sources

- G.-M. Angeletos and A. Pavan, "Efficient use of information and social value of information", *Econometrica* 75(4):1103–1142, 2007, <https://doi.org/10.1111/j.1468-0262.2007.00783.x>, Section 6.5, Corollaries 10 and 11 and footnote 19 (printed pp.1128–1129), and the Appendix proofs (printed pp.1140–1141).
