# Takeover of healthy cells by a lytic–lysogenic virus

**Model.** In the healthy/infected cell process $(X(t), Y(t))$ of the lysis–lysogeny branching model, healthy cells are replaced by $k$ healthy cells at rate $p_k$, infected cells by $k \ge 1$ infected cells at rate $p_k$, and an infected cell dies at rate $p_0 + \lambda$ ($\lambda \ge 0$), bursting and converting $\min(X, \Gamma)$ healthy cells into infected cells, where $\Gamma \sim (\gamma_k)_{k \ge 0}$ independently. The laws $(p_k)_{k \ge 0}$ and $(\gamma_k)_{k \ge 0}$ have finite means, and $p_1 \ne 1$. Let $\xi \sim (p_k)$ and

$$\alpha = E(\xi) - 1$$

be the Malthusian parameter of the healthy population in the absence of virus. Let $T_X = \inf\{t \ge 0 : X(t) = 0\}$.

**Proposition.** Suppose $p_0 > 0$ or $\lambda > 0$, and $X(0), Y(0) \ge 1$. Then

$$P(T_X < \infty) = 1 \iff \alpha \le 0 \ \text{ or } \ \gamma_0 = 0.$$

So when every lysis infects at least one available healthy cell, the virus eliminates the healthy population almost surely; otherwise a supercritical healthy population survives with positive probability.

## Sources

- J. E. Björnberg, T. Britton, E. I. Broman and E. Natan, "A stochastic model for virus growth in a cell population", arXiv:1112.4694 (2011), Proposition 3.1, Proposition 3.2 and the Malthusian parameters in Section 3, <https://doi.org/10.48550/arXiv.1112.4694>.
