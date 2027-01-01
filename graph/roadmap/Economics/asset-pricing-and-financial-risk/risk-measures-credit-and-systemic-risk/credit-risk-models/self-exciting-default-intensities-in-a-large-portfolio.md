# Self-exciting default intensities in a large portfolio

On a probability space carry independent standard Brownian motions $W^1, W^2, \dots$ and $V$, and i.i.d. standard exponential random variables $e_1, e_2, \dots$, independent of the Brownian motions. A *systematic factor* is the Ornstein–Uhlenbeck process $X$ with $dX_t = -\gamma X_t \, dt + dV_t$, $X_0 = 0$, for a constant $\gamma > 0$.

*Pool.* For $N \ge 1$, a pool of $N$ firms has firm types

$$
p^{N,n} = (\alpha^{N,n}, \bar\lambda^{N,n}, \sigma^{N,n}, \beta^C_{N,n}, \beta^S_{N,n}) \in \mathbb{R}^4_+ \times \mathbb{R}
$$

and initial intensities $\lambda^{N,n}_\circ \ge 0$, $n = 1, \dots, N$, and a systematic loading $\varepsilon_N > 0$. A *default intensity system* for the pool is a family of non-negative processes $\lambda^{N,1}, \dots, \lambda^{N,N}$ with

$$
d\lambda^{N,n}_t = -\alpha^{N,n} (\lambda^{N,n}_t - \bar\lambda^{N,n}) \, dt + \sigma^{N,n} \sqrt{\lambda^{N,n}_t} \, dW^n_t + \beta^C_{N,n} \, dL^N_t + \varepsilon_N \beta^S_{N,n} \lambda^{N,n}_t \, dX_t , \qquad \lambda^{N,n}_0 = \lambda^{N,n}_\circ ,
$$

where firm $n$ defaults at

$$
\tau^{N,n} = \inf\Big\{ t \ge 0 : \int_0^t \lambda^{N,n}_s \, ds \ge e_n \Big\}
$$

and

$$
L^N_t = \frac{1}{N} \sum_{n=1}^N \mathbf{1}_{\{\tau^{N,n} \le t\}}
$$

is the default rate of the pool.

*Interpretation of the terms.* The drift pulls the intensity of firm $n$ toward its long-run level $\bar\lambda^{N,n}$ at the rate $\alpha^{N,n}$; the square-root diffusion term carries firm-specific risk; each default in the pool raises the intensity of firm $n$ by $\beta^C_{N,n}/N$ (contagion), and the effect then decays at the rate $\alpha^{N,n}$; the last term exposes firm $n$ to the systematic factor with loading $\varepsilon_N \beta^S_{N,n}$.

*Standing assumptions for the large-pool limit.* The types and initial intensities are bounded uniformly in $N$ and $n$; the empirical distributions $\frac{1}{N} \sum_n \delta_{p^{N,n}}$ and $\frac{1}{N} \sum_n \delta_{\lambda^{N,n}_\circ}$ converge weakly to probability measures $\pi$ on $\mathbb{R}^4_+ \times \mathbb{R}$ and $\Lambda_\circ$ on $\mathbb{R}_+$; and $\varepsilon_N \to 0$.

The model is a reduced-form model of correlated defaults: the defaults of different firms are linked both by the common factor and by the contagion term, which makes intensities self-exciting.

## Expansion

Statement prerequisites:

- The definitions use only the notions introduced on this page.

Proof prerequisites:

- The page states definitions only; nothing on it needs a proof.

## Sources

- K. Giesecke, K. Spiliopoulos and R. B. Sowers, “Default clustering in large portfolios: typical events”, *The Annals of Applied Probability* 23(1) (2013), 348–385, <https://doi.org/10.1214/12-AAP845>; the publisher's electronic reprint (differing only in pagination and typographic detail): <https://arxiv.org/abs/1104.1773v3>: Section 2 (the intensity system (2.1), the default times and the default rate (2.2)–(2.3), the systematic factor (2.4), the interpretation of the terms, and Assumptions 2.2–2.3).
