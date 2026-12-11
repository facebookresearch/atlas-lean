# Risk aversion lowers and can destabilize the uniform endemic equilibrium of network actSIS

**Setting.** Use the [network actSIS model](transcritical-onset-of-endemic-equilibria-in-the-network-actsis-model.md) with homogeneous parameters $\delta_j = \delta > 0$ and $\alpha_j = \alpha$ for all $j$, where $\alpha : [0,1] \to [0,1]$ is $C^1$ with $\alpha(0) > 0$. Call $\alpha$ a *risk-aversion strategy* if $\alpha'(p) < 0$ for all $p \in (0,1)$, i.e. populations cut contacts as perceived infection rises. A standard example is the saturating response

$$
\alpha_A(p) = \frac{\mu^\nu (1-p)^\nu}{p^\nu (1-\mu)^\nu + \mu^\nu (1-p)^\nu}, \qquad \mu \in (0,1),\ \nu > 1 .
$$

**Statement.**

1. *Well-mixed comparison.* For the well-mixed SIS model $\dot p = \bar\beta(1-p)p - \delta p$ and the well-mixed actSIS model with the same $\bar\beta > \delta/\alpha(0)$ (so also $\bar\beta > \delta$) and a risk-aversion strategy $\alpha$, the endemic infection levels satisfy $p^*_{\mathrm{SIS}} \ge p^*_{\mathrm{actSIS}}$.
2. *Uniform endemic equilibrium (UEE).* Let $A$ and $\hat A$ be adjacency matrices of connected regular graphs with degrees $d$ and $\hat d$. The network SIS model has the unique, globally stable endemic equilibrium $p^*_{\mathrm{SIS}}\mathbf 1$ with

$$
p^*_{\mathrm{SIS}} = 1 - \frac{\delta}{\bar\beta d},
$$

and the endemic equilibrium of network actSIS that bifurcates from the infection-free state is $(p^*\mathbf 1, p^*\mathbf 1)$, where $p^* = p^*_{\mathrm{actSIS}}$ solves

$$
\bar\beta d\,(1-p^*)\,\alpha(p^*) = \delta ;
$$

it exists for all $\bar\beta > \delta/(d\,\alpha(0))$, the threshold $\bar\beta^*$ of the network actSIS model for these parameters. The source's Lemma V.2 prints "This equilibrium exists for all $\bar\beta > \delta/d$"; that is the threshold only when $\alpha(0) = 1$ (as for $\alpha_A$), and it fails otherwise: for $\alpha(p) = (1-p)/2$ and $\bar\beta = 1.5\,\delta/d$ the equation becomes $(1-p^*)^2 = 4/3$, with no root in $(0,1)$. The same correction, $\bar\beta > \delta/\alpha(0)$, applies to item 1.
3. *Risk aversion lowers the UEE.* If in addition $\alpha$ is a risk-aversion strategy and $\bar\beta > \delta/(d\,\alpha(0))$, then $p^*_{\mathrm{SIS}}\mathbf 1 \succeq p^*_{\mathrm{actSIS}}\mathbf 1$ componentwise.
4. *Loss of stability.* Assume in addition that $\alpha$ is a risk-aversion strategy and that $A$ and $\hat A$ are symmetric and commute, $A\hat A = \hat A A$. Define

$$
g(p) = -p + (1-p)\left( \lambda_{\max}\!\left( \frac{1}{d}A + \frac{1}{\hat d}\,\frac{\alpha'(p)}{\alpha(p)}\, p\, \hat A \right) - 1 \right).
$$

Along the branch, $\bar\beta = \delta/\bigl(d(1-p^*)\alpha(p^*)\bigr)$ increases with $p^*$ (since $\alpha' < 0$) from $\bar\beta^* = \delta/(d\,\alpha(0))$, and the UEE is locally exponentially stable if $g(p^*) < 0$ and unstable if $g(p^*) > 0$. In particular, if $g < 0$ on $(0, p_2)$ and $g > 0$ on $(p_2, p_3)$ for some $0 < p_2 < p_3 \le 1$, and $\bar\beta_i = \delta/\bigl(d(1-p_i)\alpha(p_i)\bigr)$ (with $\bar\beta_3 = \infty$ if $p_3 = 1$), then $\bar\beta_2 > \bar\beta^*$, the UEE is locally exponentially stable for $\bar\beta^* < \bar\beta < \bar\beta_2$, and it is unstable for $\bar\beta_2 < \bar\beta < \bar\beta_3$.

This item corrects the source's Theorem V.4 in two places. The source prints $g(p) = -\delta p + (1-p)\bigl(\lambda_{\max}(\cdots) - 1\bigr)$, taken from its Jacobian, whose top-left block it prints as $-\delta(1 + \bar\beta d p^*\alpha(p^*))I + \frac{\delta}{d}A$; the derivative of the infection equation gives $-(\delta + \bar\beta d p^*\alpha(p^*))I + \frac{\delta}{d}A = -\frac{\delta}{1-p^*}I + \frac{\delta}{d}A$ instead, which leads to $-p$ in place of $-\delta p$; the two agree only at $\delta = 1$. (With the printed $g$, the two-node graph with one edge ($A = \hat A$, $a_{12} = a_{21} = 1$, $a_{11} = a_{22} = 0$), $\alpha = \alpha_A$ with $\mu = 1/2$, $\nu = 4$, $\delta = 0.5$ and $\tau_s = 1$ has $p_2 \approx 0.4556$, yet at $p^* = 0.46$ the Jacobian blocks on $(1,1)$ and $(1,-1)$ have negative traces and positive determinants, so the UEE is stable there.) Second, the source's Schur-complement step drops the factor $1/(1 + \tau_s\lambda)$ on the $\hat A$ term, so it detects only crossings of a zero eigenvalue; for symmetric commuting $A$ and $\hat A$ the Jacobian splits into $2\times2$ blocks with negative trace, which rules out other crossings. The source states the theorem for all connected regular graphs without the commutation condition, and with "If $p_2$ is a unique solution to $g(p) = 0$ in $(0,1)$, then the UEE is unstable for all $\bar\beta > \bar\beta_2$", which needs $g$ to change sign at $p_2$ and stay positive beyond it.

Thus, unlike network SIS, where the endemic equilibrium is unique and stable above threshold, the uniform state of network actSIS can lose stability. Numerically this happens when the communication graph is sparse (small $\hat d$), and the network then settles to a non-uniform endemic state in which some populations over- and others under-estimate the average risk.

## Depends on

- [Transcritical onset of endemic equilibria in the network actSIS model](transcritical-onset-of-endemic-equilibria-in-the-network-actsis-model.md)
- [For $R_0 > 1$, global asymptotic stability of the endemic equilibrium of the SIS model](../../../../sir-seir-and-sis-models/sis-epidemic-model/endemic-globally-asymptotically-stable.md)

## Proof sketch

For items 1 and 3 interpolate between the models with $\gamma(p,s) = (1-s) + s\,\alpha(p)$, $s \in [0,1]$: the equilibrium equation $\bar\beta d\,\gamma(p^*,s)(1-p^*) = \delta$ (with $d = 1$ in the well-mixed case) gives SIS at $s = 0$ and actSIS at $s = 1$. Implicit differentiation yields

$$
\frac{dp^*}{ds} = \frac{(1-p^*)(1-\alpha(p^*))}{s\bigl(\alpha'(p^*)(1-p^*) + 1 - \alpha(p^*)\bigr) - 1},
$$

whose numerator is positive and whose denominator is negative whenever $\alpha' < 0$, so $p^*$ decreases from the SIS to the actSIS value. For item 4, at $(p^*\mathbf 1, p^*\mathbf 1)$ the equilibrium identity reduces the Jacobian to a $2\times2$ block matrix; Schur's determinant formula shows that a zero eigenvalue of the Jacobian is a zero eigenvalue of $-(\delta + \bar\beta d p^*\alpha(p^*))I + \frac{\delta}{d}A + \frac{\delta}{\hat d}\frac{\alpha'(p^*)}{\alpha(p^*)}p^*\hat A$, whose largest eigenvalue equals $\delta g(p^*)/(1-p^*)$. Here $-(\delta + \bar\beta d p^*\alpha(p^*))I = -\frac{\delta}{1-p^*}I$ by the equilibrium identity. When $A$ and $\hat A$ are symmetric and commute, on each joint eigenvector pair $(a, \hat a)$ the Jacobian is a $2\times2$ block with diagonal entries $-\delta/(1-p^*) + \delta a/d$ and $-1/\tau_s$ and off-diagonal entries $\delta p^*\alpha'(p^*)/\alpha(p^*)$ and $\hat a/(\tau_s\hat d)$, whose trace is negative since $a \le d$; its determinant is positive for every pair exactly when $g(p^*) < 0$. Stability is therefore governed by the sign of $g$ along the equilibrium branch, and the sign changes give $\bar\beta_2$ and $\bar\beta_3$ through the equilibrium identity.

## Sources

- Anastasia Bizyaeva, Marcela Ordorica Arango, Yunxiu Zhou, Simon Levin and Naomi Ehrich Leonard, "Active Risk Aversion in SIS Epidemics on Networks", in *2024 American Control Conference (ACC)*, IEEE, 2024, 4428–4433, <https://doi.org/10.23919/acc60939.2024.10644997>. Preprint version: arXiv:2311.02204 (2023), Lemma V.1, Lemma V.2, Theorem V.3 and Theorem V.4, <https://doi.org/10.48550/arXiv.2311.02204>.
