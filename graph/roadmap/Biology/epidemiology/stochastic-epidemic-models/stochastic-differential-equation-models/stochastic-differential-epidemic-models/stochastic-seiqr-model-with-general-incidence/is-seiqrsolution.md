# Global Itô solution of the stochastic SEIQR system

Fix rates $p$, an incidence function
$h$, real noise coefficients $σ_i$, a filtration $F$, a measure $P$ and real drivers $B_i$.
Indices $0$ through $4$ correspond to the susceptible, exposed, infectious, quarantined and
recovered populations. The Brownian laws are imposed separately. A solution $X$ from state $x$
is progressive, has almost surely continuous paths and starts at $x$ almost surely.
For a common sequence of finite stopping times increasing almost surely to infinity, each
coordinate satisfies the stopped equation for
$dX_i = a_i(X)\,dt + σ_i X_i\,dB_i$, where $a$ is the general-incidence SEIQR drift.
For each stop and each time $t$, the drift is pathwise integrable up to the earlier time
almost surely. The noise integrand, set to zero after the stop, is Itô-approximable on
$[0,t]$ and the equation holds almost surely at that time with the $L^2$ Itô integral.
Positivity is not part of the solution definition.

## Sources

- [B. Boukanjime and M. Maama, *Stochastic dynamics and probability analysis for a generalized epidemic model with environmental noise* (arXiv:2412.00405, 2024, Section 2)](<https://arxiv.org/abs/2412.00405>) (not read; unverified).
