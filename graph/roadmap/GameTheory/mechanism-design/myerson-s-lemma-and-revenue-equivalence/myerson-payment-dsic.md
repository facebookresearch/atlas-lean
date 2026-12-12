# Myerson payments make a monotone allocation rule incentive compatible

Let $x \colon \mathbb{R} \to \mathbb{R}$ be an allocation rule of one bidder, the other bids held fixed, that is nondecreasing on $[0, \infty)$, and let $p(z) = z\,x(z) - \int_0^z x(t)\,dt$ be its [Myerson payment](myerson-payment.md). Then truthful bidding is optimal among nonnegative bids: for every value $v \ge 0$ and every bid $b \ge 0$,

$$v\,x(b) - p(b) \le v\,x(v) - p(v).$$

No integrability of $x$ is assumed; monotonicity on $[0, \infty)$ makes $x$ integrable on every bounded interval in $[0, \infty)$.

## Sources

- R. B. Myerson, "Optimal auction design", *Mathematics of Operations Research* 6(1) (1981), 58–73.
