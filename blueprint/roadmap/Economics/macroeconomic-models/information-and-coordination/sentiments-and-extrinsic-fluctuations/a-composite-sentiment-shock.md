# A composite sentiment shock

In the setting of [sentiment shocks with imperfect communication](sentiment-shocks-with-imperfect-communication.md), fix a period $t$ and an integer $H \ge 2$, and let productivity be $\log A_{it} = a_i + \bar a_t$, with
$a_i$ normal and independent across islands and $\bar a_t$ commonly known. Island $i$, matched with $j$, observes $a_i$ and the signals

$$x^1_{it} = \log A_{jt} + \xi^1_t + u^1_{it},\qquad x^h_{it} = x^{h-1}_{jt} + \xi^h_t + u^h_{it}\quad(2 \le h \le H),$$

with aggregate components $\xi^h_t$ and idiosyncratic components $u^h_{it}$, all normal with mean zero and positive variances, independent across $h$, islands and of
one another. Since $\bar a_t$ is commonly known, work with the signals net of it, $\tilde x^h_{it} = x^h_{it} - \bar a_t$, which satisfy $\tilde x^1_{it} = a_j + \xi^1_t + u^1_{it}$ and
$\tilde x^h_{it} = \tilde x^{h-1}_{jt} + \xi^h_t + u^h_{it}$, and write $X_i = (a_i, \tilde x^1_{it}, \dots, \tilde x^H_{it})$. A *log-linear equilibrium* is a solution of the best-response condition (8) of the form $\log y_i = \chi\bar a_t + \varphi\cdot X_i$, up to a constant,
with $\chi \in \mathbb R$ and $\varphi \in \mathbb R^{H+1}$.

**Proposition 4, for log-linear equilibria.** There is exactly one log-linear equilibrium. In it,

$$\log Y_t = \Phi\bar a_t + \alpha\bar\xi_t,\qquad \log B_t = \Phi\bar a_t + \bar\xi_t,$$

up to constants, with $\Phi = 1/(1 - \vartheta) > 0$, where $\bar\xi_t$ is a linear combination of $(\xi^1_t, \dots, \xi^H_t)$.

*Proof.*

- *Reduction.* As for the [two-signal example](sentiment-shocks-with-imperfect-communication.md), under a log-linear strategy $\log y_j$ is normal given $i$'s information with a constant conditional variance, so (8)
    becomes, up to a constant,

    $$\log y_i = \frac{1 - \alpha}{1 - \vartheta}(a_i + \bar a_t) + \alpha\,\mathbb E_i[\log y_j] .$$

- *Projection.* The vector $(X_i, X_j)$ is jointly normal given $\bar a_t$, and by symmetry $X_i$ and $X_j$ have the same covariance matrix $\Sigma$, which is invertible. So
    $\mathbb E_i[X_j] = \Pi X_i$ up to a constant, with $\Pi = C\Sigma^{-1}$ and $C = \mathrm{Cov}(X_j, X_i)$.

- *Coefficients.* Matching coefficients gives $\chi = (1 - \alpha)/(1 - \vartheta) + \alpha\chi$, so $\chi = 1/(1 - \vartheta)$, and

    $$\varphi^\top(I - \alpha\Pi) = \frac{1 - \alpha}{1 - \vartheta}e_1^\top .$$

- *Solvability.* $\Pi$ is similar to $\Sigma^{-1/2}C\Sigma^{-1/2}$, and for unit vectors $v$ and $w$, $v^\top\Sigma^{-1/2}C\Sigma^{-1/2}w$ is the covariance of two random variables of variance $1$, so by
    the Cauchy–Schwarz inequality the operator norm, and hence the spectral radius of $\Pi$, is at most $1$. As $\alpha < 1$, $I - \alpha\Pi$ is invertible, and $\varphi$ is unique.

- *Aggregates.* Given the aggregate state, the cross-sectional mean of $X_i$ is $M\xi_t$ for a fixed matrix $M$, since $a_i$ and the $u^h_{it}$ average to $0$. So $\log Y_t = \chi\bar a_t + \varphi^\top M\xi_t$; put
    $\bar\xi_t = \varphi^\top M\xi_t/\alpha$. Solving the reduced condition for $\mathbb E_i[\log y_j]$ and averaging,

    $$\log B_t = \frac1\alpha\Bigl(\log Y_t - \frac{1 - \alpha}{1 - \vartheta}\bar a_t\Bigr) = \chi\bar a_t + \bar\xi_t,$$

    since $\chi - (1 - \alpha)/(1 - \vartheta)$ equals $\alpha\chi$. $\square$

The source states Proposition 4 for "the equilibrium" of this economy, with $\Psi = \alpha$, and proves it by guessing and verifying a log-linear form; as for its two-signal
example, the type space is not compact and log-linear strategies are unbounded, so this page states existence and uniqueness among log-linear strategies.
The page writes strategies in the signals net of the commonly known $\bar a_t$, so that the cross-sectional mean of $X_i$ is $M\xi_t$ and
$\chi = 1/(1 - \vartheta)$ hold exactly; the aggregates are unchanged. The solvability of the coefficient system is this page's own; the source's further characterization of the average forecast of aggregate output is not
stated here.

## Depends on

- [Sentiment shocks with imperfect communication](sentiment-shocks-with-imperfect-communication.md)

## Proof depends on

- [Cauchy–Schwarz inequality](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

- G.-M. Angeletos and J. La'O, "Sentiments", *Econometrica* 81(2):739–779, 2013, <https://doi.org/10.3982/ecta10008>, Section 5, the information structure and Proposition 4 with (10) (pp.753–754), and Appendix A, the proof of Proposition 4 with (22)–(25) (pp.772–773).
