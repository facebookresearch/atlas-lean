# Lyapunov exponent of a quasiperiodic Schrödinger cocycle

The Lyapunov exponent $L(\omega, E)$ of a quasiperiodic Schrödinger cocycle is the nonnegative asymptotic exponential growth rate of the transfer matrices $M_N(\theta, \omega, E)$, guaranteed to exist by subadditivity.

Let $M_N(\theta, \omega, E) \in \mathrm{SL}_2(\mathbb{R})$ be the $N$-step transfer-matrix cocycle of a discrete quasiperiodic Schrödinger operator $H_{\theta, \omega}$ with real-analytic potential $v : \mathbb{T} \to \mathbb{R}$, frequency $\omega \in \mathbb{T}$, and energy $E \in \mathbb{R}$.

For each integer $N \ge 1$, define the finite-scale average Lyapunov exponent

$$L_N(\omega, E) = \frac{1}{N} \int_{\mathbb{T}} \log \|M_N(\theta, \omega, E)\|\,d\theta,$$

where $\|\cdot\|$ denotes the Euclidean operator norm on $\mathbb{R}^2$ (so $\|M\| \ge 1$ and $\log \|M\| \ge 0$ for every $M \in \mathrm{SL}_2(\mathbb{R})$). Because the sequence $a_N = N L_N(\omega, E)$ is subadditive ($a_{N+K} \le a_N + a_K$ by submultiplicativity of the operator norm and translation invariance of Lebesgue measure on $\mathbb{T}$), Fekete's lemma guarantees existence of the limit

$$L(\omega, E) = \lim_{N \to \infty} L_N(\omega, E) = \inf_{N \ge 1} L_N(\omega, E) \in [0, \infty).$$

When $\omega$ is irrational, Kingman's subadditive ergodic theorem further shows that $N^{-1} \log \|M_N(\theta, \omega, E)\| \to L(\omega, E)$ for Lebesgue-almost every $\theta \in \mathbb{T}$.

## Depends on

- [Quasiperiodic Schrödinger operator and $\mathrm{SL}_2(\mathbb{R})$ transfer cocycle](quasiperiodic-schrodinger-operator-and-transfer-cocycle.md)

## Proof depends on

- [Quasiperiodic Schrödinger operator and $\mathrm{SL}_2(\mathbb{R})$ transfer cocycle](quasiperiodic-schrodinger-operator-and-transfer-cocycle.md)
- [Kingman's subadditive ergodic theorem (nonnegative case)](../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/kingman-s-subadditive-ergodic-theorem/kingman-subadditive.md)

## Sources

- J. Bourgain, *Green's Function Estimates for Lattice Schrödinger Operators and Applications*, Princeton University Press (2005), [DOI: 10.1515/9781400837144](https://doi.org/10.1515/9781400837144).
- J. Bourgain and M. Goldstein, *On nonperturbative localization with quasi-periodic potential*, Ann. of Math. 152(3) (2000), 835–879, §1, [DOI: 10.2307/2661356](https://doi.org/10.2307/2661356).
