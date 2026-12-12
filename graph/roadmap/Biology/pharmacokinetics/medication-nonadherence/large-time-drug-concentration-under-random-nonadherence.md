# Large-time drug concentration under random nonadherence

In the one-compartment oral nonadherence model with a stationary irreducible Markov history chain, the drug concentration converges in distribution at each phase of the dosing cycle to the pullback attractor $C(t)$, and almost-sure long-time averages of every positive power agree with the corresponding ensemble moments of $C(t)$ and its interval exposure.

**Setting.** Work in the [one-compartment oral nonadherence model](one-compartment-oral-nonadherence-model.md) with $k_a, k_e > 0$ ($k_a \neq k_e$), $m \ge 0$, stationary irreducible Markov history chain $\{X_n\}_{n \in \mathbb{Z}}$ on $\{0, 1\}^{m+1}$, and dosing protocol $f : \{0, 1\}^{m+1} \to [0, \infty)$.

**Theorem.**

1. *Convergence in distribution.* For every phase $t \in [0, \tau]$, as $N \to \infty$,

    $$
    c(N\tau + t) \xrightarrow{\mathcal{D}} C(t) = \kappa\big(\alpha^{t/\tau} A - \beta^{t/\tau} B\big).
    $$

2. *Pointwise ergodic and ensemble moment convergence.* For every $t \in [0, \tau]$ and every real $j > 0$, almost surely,

    $$
    \lim_{N \to \infty}\frac{1}{N}\sum_{n=0}^{N-1} c(n\tau + t)^j = \lim_{N \to \infty}\mathbb{E}\big[c(N\tau + t)^j\big] = \mathbb{E}\big[C(t)^j\big].
    $$

3. *Time-averaged and interval-AUC moment convergence.* For every real $j > 0$, almost surely,

    $$
    \lim_{T \to \infty}\frac{1}{T}\int_0^T c(t)^j\,dt = \lim_{N \to \infty}\frac{1}{\tau}\int_0^\tau \mathbb{E}\big[c(N\tau + t)^j\big]\,dt = \frac{1}{\tau}\int_0^\tau \mathbb{E}\big[C(t)^j\big]\,dt,
    $$

    $$
    \lim_{N \to \infty}\frac{1}{N}\sum_{n=0}^{N-1}\left(\int_{n\tau}^{(n+1)\tau} c(t)\,dt\right)^j = \lim_{N \to \infty}\mathbb{E}\left[\left(\int_0^\tau c(N\tau + t)\,dt\right)^j\right] = \mathbb{E}\big[\mathrm{AUC}^j\big].
    $$

In particular, the relative mean $\mu$ and relative root-mean-square error $\varepsilon$ satisfy almost surely

$$
\mu = \frac{1}{C_0 \tau}\int_0^\tau \mathbb{E}[C(t)]\,dt, \qquad \varepsilon = \frac{1}{C_0}\sqrt{\frac{1}{\tau}\int_0^\tau \Big(\mathbb{E}[C(t)^2] - 2 C_0 \mathbb{E}[C(t)] + C_0^2\Big)\,dt}.
$$

## Depends on

- [One-compartment oral nonadherence model](one-compartment-oral-nonadherence-model.md)

## Proof depends on

- [One-compartment oral nonadherence model](one-compartment-oral-nonadherence-model.md)

## Proof sketch

Define the truncated pullback concentration

$$
C_{M, N}(t) = \kappa\big(\alpha^{t/\tau} A_{M, N} - \beta^{t/\tau} B_{M, N}\big),
$$

with $A_{M, N} = \sum_{n=M}^N \alpha^{N-n} f(X_n)$ and $B_{M, N} = \sum_{n=M}^N \beta^{N-n} f(X_n)$. Because $\{0, 1\}^{m+1}$ is finite, $f$ is bounded, so $C_{-\infty, N}(t) = \lim_{M \to -\infty} C_{M, N}(t)$ exists almost surely by the Weierstrass M-test, and stationarity gives $c(N\tau + t) = C_{0, N}(t) =_{\mathrm{d}} C_{-N, 0}(t) \to C(t)$ almost surely as $N \to \infty$, yielding part 1 and (by bounded convergence) the ensemble moment limits. Since $\{X_n\}$ is stationary and irreducible on a finite state space, $\{C_{-\infty, n}(t)\}$ is stationary and ergodic, so Birkhoff's ergodic theorem gives the almost-sure Cesàro limit for $C_{-\infty, n}(t)^j$. The truncation error $0 \le C_{-\infty, n}(t) - C_{0, n}(t) \le K \gamma^n$ decays geometrically with $\gamma = \max\{\alpha, \beta\} \in (0, 1)$, so $C_{-\infty, n}(t)^j - C_{0, n}(t)^j$ is bounded by a geometrically decaying sequence (via the binomial theorem for integer $j$ and subadditivity of $x \mapsto x^{j - \lfloor j \rfloor}$ for non-integer $j$), establishing parts 2 and 3.

## Sources

- Elijah D. Counterman and Sean D. Lawley, "Designing Drug Regimens that Mitigate Nonadherence", *Bulletin of Mathematical Biology* 84(1) (2022), 20, <https://doi.org/10.1007/s11538-021-00976-3>; theorem and proof locators verified in the authors' manuscript arXiv:2108.08358 (2021), Section 3.2 (Theorem 1, Eqs. (26)–(31)) and Appendix (Proof of Theorem 1, Eqs. (55)–(65)), <https://doi.org/10.48550/arXiv.2108.08358>.
