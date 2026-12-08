# Ben Arous–Mei–Montanari–Nica spiked tensor landscape complexity and SNR threshold

For fixed SNR $\lambda > 0$ and $p \ge 3$, the spiked Gaussian $p$-tensor landscape has exact annealed complexities $S_\star(m, x)$ and $S_0(m, x)$, exhibiting a sharp informative-cap threshold $\lambda_c(p) = \sqrt{\frac{1}{2p} \frac{(p-1)^{p-1}}{(p-2)^{p-2}}}$ alongside persistent equatorial traps.

Let $p \ge 3$ and $\lambda > 0$ be fixed, and consider the spiked Gaussian $p$-tensor landscape $f(\sigma) = \lambda \langle \sigma, u\rangle^p + (2N)^{-1/2} \langle \mathbf{W}, \sigma^{\otimes p}\rangle$ on $S^{N-1}(1)$. Define the GOE logarithmic-potential function

$$
\Phi_\star(t) := \begin{cases}
\dfrac{t^2}{4} - \dfrac{1}{2}, & |t| \le 2, \\[8pt]
\dfrac{t^2}{4} - \dfrac{1}{2} - \dfrac{|t|}{4}\sqrt{t^2 - 4} + \log\Bigl(\dfrac{|t|}{2} + \sqrt{\dfrac{t^2}{4} - 1}\Bigr), & |t| > 2,
\end{cases}
$$

and define the total critical-point and local-maximum complexity functions on $(-1, 1) \times \mathbb{R}$ by

$$
S_\star(m, x) := \frac{1}{2}\bigl(\log(p - 1) + 1\bigr) + \frac{1}{2}\log(1 - m^2) - p \lambda^2 m^{2p - 2}(1 - m^2) - (x - \lambda m^p)^2 + \Phi_\star\Bigl(\sqrt{\frac{2 p}{p - 1}}\, x\Bigr),
$$

$$
S_0(m, x) := S_\star(m, x) - L\bigl(\theta(m),\, t(x)\bigr),
$$

where $\theta(m) = \sqrt{2p(p-1)}\,\lambda m^{p-2}(1 - m^2)$, $t(x) = \sqrt{2p/(p-1)}\,x$, and $L(\theta, t)$ is Maïda's spiked-GOE top-eigenvalue rate function.

**Theorem (Ben Arous–Mei–Montanari–Nica, 2019, §2: Theorems 1–2 and Propositions 1–2).** For every fixed $\lambda > 0$, $p \ge 3$, and Borel sets $M \subset [-1, 1]$ and $E \subset \mathbb{R}$:

1. (Asymptotic complexity bounds.) Both $\operatorname{Crt}_{N, \star}(M, E)$ and $\operatorname{Crt}_{N, 0}(M, E)$ satisfy the large-deviation upper and lower bounds

$$
\sup_{m \in M^\circ,\, x \in E^\circ} S_\star(m, x)
\le \liminf_{N \to \infty} \frac{1}{N}\log \mathbb{E}\bigl[\operatorname{Crt}_{N, \star}(M, E)\bigr]
\le \limsup_{N \to \infty} \frac{1}{N}\log \mathbb{E}\bigl[\operatorname{Crt}_{N, \star}(M, E)\bigr]
\le \sup_{m \in \overline{M},\, x \in \overline{E}} S_\star(m, x),
$$

and the identical pair of inequalities holds with $\operatorname{Crt}_{N, 0}$ and $S_0$ in place of $\operatorname{Crt}_{N, \star}$ and $S_\star$.

2. (Sharp informative-region SNR threshold.) Define the critical correlation $m_c(\lambda, p) := \bigl(\frac{p - 2}{\lambda \sqrt{2p(p-1)}}\bigr)^{1/p}$ and the exact *landscape signal-to-noise threshold*

$$
\lambda_c(p) := \sqrt{\frac{1}{2 p}\, \frac{(p - 1)^{p - 1}}{(p - 2)^{p - 2}}}.
$$

For $m \in [m_c, 1]$, the energy-maximized complexity $S_\star(m) := \max_x S_\star(m, x) = S_G(m)$ satisfies $S_G(m) \le 0$ for every $\lambda > 0$. If $\lambda < \lambda_c(p)$, then $S_G(m) < 0$ strictly on $[m_c, 1]$ (informative critical points are exponentially rare). If $\lambda \ge \lambda_c(p)$, then $S_G(m) = 0$ has a unique zero $m_*(\lambda) \in [m_c, 1)$ solving $m^{2p-4}(1 - m^2) = (2 p \lambda^2)^{-1}$, yielding informative critical points with zero exponential complexity (no exponentially many spurious informative extrema).

3. (Persistent equatorial band.) For every fixed $\lambda > 0$, uninformative local maxima remain exponentially numerous in expectation around the equator $m = 0$, with equatorial maximum complexity $S_0(0) = \frac{1}{2}\log(p - 1) - \frac{p - 2}{p} > 0$, and for large $\lambda$ this positive-complexity equatorial band shrinks with width $\Theta(\lambda^{-1/(p-2)})$.

## Depends on

- [Spiked Gaussian tensor model and maximum-likelihood landscape](spiked-tensor-model-and-mle-landscape.md): spiked Gaussian $p$-tensor landscape and counters $\mathrm{Crt}_{N,\star}, \mathrm{Crt}_{N,0}$
- [Spiked tensor conditional Hessian as a rank-one GOE perturbation](spiked-hessian-rank-one-goe-perturbation.md): rank-one deformed GOE Hessian law and Maïda rate $L(\theta, t)$
- [Kac–Rice formula for critical points on spheres](kac-rice-formula-for-critical-points-on-spheres.md): Kac–Rice formula on $S^{N-1}(1)$
- [GOE determinant representation and semicircle logarithmic potential](goe-determinant-representation-and-semicircle-potential.md): semicircle logarithmic potential $\Phi_\star$

## Proof depends on

- [Kac–Rice formula for critical points on spheres](kac-rice-formula-for-critical-points-on-spheres.md): slicing $S^{N-1}(1)$ by latitude $m = \langle \sigma, u\rangle$ with area factor $(1 - m^2)^{(N-2)/2}$
- [Spiked tensor conditional Hessian as a rank-one GOE perturbation](spiked-hessian-rank-one-goe-perturbation.md): exact conditional Hessian law and Maïda spiked-GOE top-eigenvalue LDP
- [Ben Arous–Guionnet large deviation principle](../../../Probability/large-deviations/ben-arous-guionnet-large-deviations/ben-arous-guionnet-ldp.md): empirical spectral measure LDP for the determinant expectation of a rank-one deformed GOE

## Expansion

Break into: (1) latitude-sliced Kac–Rice integral (§5 of BMMN 2019) factoring out the $(N-2)$-sphere volume $(1 - m^2)^{(N-2)/2}$ and gradient density penalty; (2) uniform exponential asymptotics of $\mathbb{E}[|\det(W_{N-1} + \theta e_1 e_1^\top - t I)|]$ via the Harish-Chandra–Itzykson–Zuber spherical integral and Ben Arous–Guionnet LDP; (3) coupling the determinant bound with Maïda's top-eigenvalue LDP $L(\theta, t)$ for the event $W_{N-1} + \theta e_1 e_1^\top \preceq t I$; (4) explicit concave maximization over $x$ giving $S_U(m)$ for $m < m_c$ and $S_G(m) \le 0$ for $m \ge m_c$, and algebraic root analysis of $m^{2p-4}(1 - m^2) = (2 p \lambda^2)^{-1}$ yielding $\lambda_c(p)$.

## Sources

- G. Ben Arous, S. Mei, A. Montanari, and M. Nica, "The Landscape of the Spiked Tensor Model", *Communications on Pure and Applied Mathematics* 72 (2019), 2282–2330, §2 (Theorems 1–2 and Propositions 1–2), [doi:10.1002/cpa.21861](https://doi.org/10.1002/cpa.21861).
