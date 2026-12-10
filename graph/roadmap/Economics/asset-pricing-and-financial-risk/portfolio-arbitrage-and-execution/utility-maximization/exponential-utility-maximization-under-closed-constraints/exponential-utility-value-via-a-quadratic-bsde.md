# Exponential utility value via a quadratic BSDE

For the [exponential utility maximization with closed constraints](exponential-utility-maximization-with-closed-constraints.md), let

$$f(t, z) = -\frac{\alpha}{2}\,\mathrm{dist}^2_{C_t}\Big(z + \frac1\alpha\theta_t\Big) + z\theta_t + \frac{1}{2\alpha}|\theta_t|^2.$$

The BSDE $Y_t = F - \int_t^T Z_s\,dW_s - \int_t^T f(s, Z_s)\,ds$ has a unique solution $(Y, Z)$ with $Y$ bounded and $E\int_0^T |Z_s|^2\,ds < \infty$, the value function is $V(x) = -\exp(-\alpha(x - Y_0))$, and there is an optimal strategy $p^* \in \mathcal A$ with $p^*_t \in \Pi_{C_t}(Z_t + \theta_t/\alpha)$ for all $t$, almost surely.

## Depends on

- [Exponential utility maximization with closed constraints](exponential-utility-maximization-with-closed-constraints.md)

## Proof depends on

- [Martingale optimality principle for utility maximization](martingale-optimality-principle-for-utility-maximization.md)

## Proof route

The generator has quadratic growth in $z$, because $C_t$ contains points of bounded norm and $\theta$ is bounded, so Kobylanski's existence theorem for quadratic BSDEs with bounded terminal values gives a solution. For uniqueness, the difference of two solutions solves a linear BSDE whose coefficient is bounded by $c(1 + |Z^1| + |Z^2|)$; boundedness of $Y$ makes $\int Z^i\,dW$ BMO martingales, so a Girsanov change of measure with a BMO density turns the difference into a martingale vanishing at $T$. With $R^{(p)}_t = -\exp(-\alpha(X^{(p)}_t - Y_t))$, the choice of $f$ makes $R^{(p)}$ a local martingale times a nonincreasing process, constant exactly when $p_t \in \Pi_{C_t}(Z_t + \theta_t/\alpha)$; a measurable selection of such a $p^*$ is admissible by BMO arguments, and the martingale optimality principle concludes.

## Sources

- Y. Hu, P. Imkeller and M. Müller, "Utility maximization in incomplete markets", *The Annals of Applied Probability* 15(3):1691–1712, 2005, <https://doi.org/10.1214/105051605000000188>, read from the IMS electronic reprint arXiv:math/0508448v1, which differs from the original only in pagination and typographic detail: Section 2, (7)–(8), Theorem 7 with its proof, and Lemmas 11 and 12.
