# Poisson common-value first-price auctions

A single good is sold in a first-price sealed-bid auction. Its value is $v_h$ in state $h$, with probability $\rho \in (0, 1)$, and $v_\ell$ in state $\ell$, where $v_h > v_\ell \ge 0$. The number of bidders is Poisson with mean $\eta$ and is not observed. Conditional on the state $\omega$, each bidder's signal is drawn independently from a distribution $F_\omega$ on $[\underline s, \bar s]$ with continuous density $f_\omega$, where $f_h / f_\ell$ is strictly increasing and

$$
0 < \frac{f_h(\underline s)}{f_\ell(\underline s)} < \frac{f_h(\bar s)}{f_\ell(\bar s)} < \infty;
$$

the *neutral signal* $\breve s$ has $f_h(\breve s) = f_\ell(\breve s)$. Bids lie in $[v_\ell, v_h]$ (a reserve price $v_\ell$), the highest bid wins and pays its bid, ties are broken uniformly, and with no bidders the good is not allocated. A symmetric strategy $\beta$ maps signals to distributions over bids; $\pi_\omega(b; \beta)$ is the probability that bid $b$ wins in state $\omega$ against rivals using $\beta$, and

$$
U(b \mid s; \beta) = \frac{\rho f_h(s)\, \pi_h(b; \beta)(v_h - b) + (1 - \rho) f_\ell(s)\, \pi_\ell(b; \beta)(v_\ell - b)}{\rho f_h(s) + (1 - \rho) f_\ell(s)}.
$$

A strategy is a best response to $\beta$ if almost every signal bids in $\arg\max_b U(b \mid s; \beta)$, and an *equilibrium* is a strategy that is a best response to itself. For a pure strategy, the highest rival signal $s_{(1)}$ satisfies $\Pr[s_{(1)} \le s \mid \omega] = e^{-\eta(1 - F_\omega(s))}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Stephan Lauermann and Andre Speit, "Bidding in Common-Value Auctions With an Unknown Number of Competitors", Econometrica 91(2) (2023), 493–527, doi:10.3982/ECTA17793, Section 2 and Section 3.2 (pp. 495–497).
