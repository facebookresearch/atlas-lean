# Wasserstein stability estimates for transport along Lipschitz flows

For bounded Lipschitz vector fields $v$ and $w$ with flows $\Phi_t^v$ and $\Phi_t^w$, Piccoli and Rossi bound the Wasserstein distance between the pushforwards of two equal-mass absolutely continuous measures by an exponential factor times their initial distance plus a term proportional to $\|v - w\|_{C^0}$.

Let $d \ge 1$, $p \in [1, \infty)$ and $L > 0$. Let $v, w : \mathbb{R}^d \to \mathbb{R}^d$ be bounded Lipschitz vector fields with Lipschitz constant $L$, with flows $\Phi_t^v$ and $\Phi_t^w$ ($t \ge 0$), and write $\|v - w\|_{C^0} = \sup_x |v(x) - w(x)|$. Let $\mathcal{M}_0^{\mathrm{ac}}$ be the finite nonnegative Borel measures on $\mathbb{R}^d$ that are absolutely continuous with respect to Lebesgue measure and have bounded support, and let $W_p$ be the Wasserstein distance between measures of equal mass $m$, normalized by $W_p(\mu, \nu) = m^{1/p} W_p(\mu/m, \nu/m)$ as on the page defining the generalized Wasserstein distance.

**Theorem (Piccoli–Rossi).** For all $\mu, \nu \in \mathcal{M}_0^{\mathrm{ac}}$ with $\mu(\mathbb{R}^d) = \nu(\mathbb{R}^d)$ and all $t \ge 0$:

1. $W_p\bigl((\Phi_t^v)_\# \mu, (\Phi_t^v)_\# \nu\bigr) \le e^{\frac{p+1}{p} L t}\, W_p(\mu, \nu)$;
2. $W_p\bigl(\mu, (\Phi_t^v)_\# \mu\bigr) \le t\, \|v\|_{C^0}\, \mu(\mathbb{R}^d)^{1/p}$;
3. the two flows are compared by

    $$
    W_p\bigl((\Phi_t^v)_\# \mu, (\Phi_t^w)_\# \nu\bigr) \le e^{\frac{p+1}{p} L t}\, W_p(\mu, \nu) + \mu(\mathbb{R}^d)^{1/p}\, e^{L t/p}\, \frac{e^{L t} - 1}{L}\, \|v - w\|_{C^0}.
    $$

## Depends on

- [Piccoli–Rossi generalized Wasserstein distance for measures with unequal mass](generalized-wasserstein-distance-piccoli-rossi.md)
- [Measure-valued continuity equation and pushforward along characteristic flows](measure-valued-continuity-equation-and-pushforward.md)

## Proof depends on

- [Measure-valued continuity equation and pushforward along characteristic flows](measure-valued-continuity-equation-and-pushforward.md)
- [Triangle inequality for the Wasserstein distance](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein-triangle.md)
- [Gronwall inequality in integral form](../../../ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)

## Sources

- [B. Piccoli and F. Rossi, Generalized Wasserstein distance and its application to transport equations with source, *Arch. Ration. Mech. Anal.* 211 (2014), 335–358](https://doi.org/10.1007/s00205-013-0669-x), Section 1.5, Proposition 5 (Proposition 17 in arXiv:1206.3219v1).
