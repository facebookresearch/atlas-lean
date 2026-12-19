# Well-posedness of nonlocal transport equations with source in generalized Wasserstein space

Piccoli and Rossi prove existence, uniqueness and exponential stability in $W_p^{a,b}$ for the transport equation with source $\partial_t \mu + \nabla \cdot (v[\mu]\,\mu) = h[\mu]$ when the velocity field and the source depend Lipschitz-continuously, in $W_p^{a,b}$, on the measure.

Let $d \ge 1$, $p \in [1, \infty)$ and $a, b \in (0, \infty)$, and let $\mathcal{M}$ (all finite nonnegative Borel measures on $\mathbb{R}^d$) and $W_p^{a,b}$ be as on the page defining the generalized Wasserstein distance. Let $\mathcal{M}_0^{\mathrm{ac}} \subset \mathcal{M}$ be the measures that are absolutely continuous with respect to Lebesgue measure and have bounded support. Consider

$$
\partial_t \mu + \nabla \cdot \bigl(v[\mu]\,\mu\bigr) = h[\mu], \qquad \mu|_{t=0} = \mu_0 \in \mathcal{M}_0^{\mathrm{ac}}, \tag{1}
$$

on the time interval $[0, 1]$, under **Hypotheses (H)**:

1. The map $v : \mathcal{M} \to C^1(\mathbb{R}^d; \mathbb{R}^d) \cap L^\infty(\mathbb{R}^d; \mathbb{R}^d)$ is uniformly Lipschitz and uniformly bounded: there are $L, M$, independent of $\mu$, with $|v[\mu]\,(x) - v[\mu]\,(y)| \le L|x - y|$ and $|v[\mu]\,(x)| \le M$ for all $\mu \in \mathcal{M}$ and $x, y \in \mathbb{R}^d$; and there is $N$ with $\|v[\mu] - v[\nu]\|_{C^0} \le N\, W_p^{a,b}(\mu, \nu)$ for all $\mu, \nu \in \mathcal{M}$.
2. The map $h : \mathcal{M} \to \mathcal{M}_0^{\mathrm{ac}}$ has uniformly bounded mass and support: there are $P, R$ with $h[\mu]\,(\mathbb{R}^d) \le P$ and $\operatorname{supp} h[\mu] \subseteq B_R(0)$ for all $\mu \in \mathcal{M}$; and there is $Q$ with $W_p^{a,b}(h[\mu], h[\nu]) \le Q\, W_p^{a,b}(\mu, \nu)$ for all $\mu, \nu \in \mathcal{M}$.

Following the source, a **weak solution** of (1) is a map $t \mapsto \mu_t$ from $[0, 1]$ to $\mathcal{M}$ whose value at $t = 0$ is the initial datum and which satisfies (the source's eq. (15))

$$
\int_0^1 \!\! \int_{\mathbb{R}^d} \Bigl( \bigl(\partial_t f + v[\mu_t] \cdot \nabla f\bigr)\, d\mu_t + f \, dh[\mu_t] \Bigr)\, dt = 0 \qquad \text{for every } f \in C_c^\infty\bigl((0, 1) \times \mathbb{R}^d\bigr).
$$

**Theorem (Piccoli–Rossi 2014).** Assume (H). Then:

1. (**Existence.**) For every $\mu_0 \in \mathcal{M}_0^{\mathrm{ac}}$, the limit $\bar{\mu}$ in $C([0, 1], \mathcal{M})$ of the sample-and-hold Lagrangian scheme of the source is a weak solution of (1), and $\bar{\mu}_t \in \mathcal{M}_0^{\mathrm{ac}}$ for every $t \in [0, 1]$ (Proposition 7).
2. (**Stability and uniqueness.**) If $\mu_t, \nu_t$ are two solutions of (1) with initial data $\mu_0, \nu_0 \in \mathcal{M}_0^{\mathrm{ac}}$, then for $t \in [0, 1]$

    $$
    W_p^{a,b}(\mu_t, \nu_t) \le e^{t\left(\frac{p+1}{p} L + 2mN + Q + 1\right)}\, W_p^{a,b}(\mu_0, \nu_0), \qquad m = \bigl(\mu_0(\mathbb{R}^d) + P\bigr)^{1/p}.
    $$

    In particular, under (H) the solution of (1) is unique (Theorem 6).

## Depends on

- [Piccoli–Rossi generalized Wasserstein distance for measures with unequal mass](generalized-wasserstein-distance-piccoli-rossi.md)

## Proof depends on

- [Metric, completeness, weak-convergence and flat-norm properties of $W_p^{a,b}$](metric-and-topological-properties-of-generalized-wasserstein.md)
- [Wasserstein stability estimates for transport along Lipschitz flows](wasserstein-stability-of-transport-equations.md)
- [Measure-valued continuity equation and pushforward along characteristic flows](measure-valued-continuity-equation-and-pushforward.md)
- [Gronwall inequality in integral form](../../../ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)

## Sources

- [B. Piccoli and F. Rossi, Generalized Wasserstein distance and its application to transport equations with source, *Arch. Ration. Mech. Anal.* 211 (2014), 335–358](https://doi.org/10.1007/s00205-013-0669-x), Introduction (Hypotheses (H)) and Section 2: eq. (15), Proposition 7 and Theorem 6 (Proposition 19 and Theorem 20 in arXiv:1206.3219v1). The source works on $[0, 1]$, noting that this is no loss of generality.
