# Generalized Sellke construction and final size of a degree-heterogeneous epidemic

**Model (discrete heterogeneous stochastic epidemic).** In a population of $N$ individuals, take independent nonnegative integer degrees $K_i$ with common law $D$ (probabilities $d_k$), independent infectious periods $T_i$ with common law $\Gamma$ on $[0,\infty)$, and an initial set of infectives (possibly fixed). These three inputs are independent. Everyone else starts susceptible. Given the degrees and initial set, unordered pairs $i,j$ make contacts at the points of independent Poisson processes of rates $\tau K_i K_j$, with $\tau\ge 0$. A contact with an infective makes a susceptible infective. Write $X_i(t)\in\{S,I,R\}$ for the state: an individual infected at $a$ is infective on $[a,a+T_i)$ and removed thereafter, immediately if $T_i=0$. Initial infectives have $a=0$.

**Sellke construction.** Given the degrees and initial set, give each initially susceptible individual an independent resistance $Q_i\sim\mathrm{Exp}(K_i)$, taking $Q_i=\infty$ for degree zero. Give initial infectives resistance $0$. The resistances, contact processes and periods are mutually independent conditional on the degrees and initial set. Define the *infectious pressure*

$$ \Lambda(t) = \tau \int_0^t \sum_{j=1}^N K_j\, \mathbf 1_{\{X_j(u) = I\}}\, du, $$

equivalently $\tau$ times the sum of the degrees weighted by the time each individual has spent infective by $t$. The infection time of a susceptible is $\inf\{t\ge 0:Q_i<\Lambda(t)\}$, with $\inf\varnothing=\infty$ denoting no infection.

**Lemma.** The Sellke construction and the epidemic above admit a joint realisation with the same degrees, periods and initial set. They give the same law for the state process.

**Theorem (final size).** Let $Z = \lim_{t\to\infty} \sum_{j=1}^N \mathbf 1_{\{X_j(t) = R\}}$ be the final number of removed individuals. Sample degrees, resistances and infectious periods as in the Sellke construction and index individuals so that $Q_1 \le Q_2 \le \dots \le Q_N$ (initial infectives first). Then almost surely

$$ Z = \min\Big\{ 0\le i\le N \ :\ Q_{i+1} > \tau \sum_{j=1}^{i} K_j T_j \Big\}, $$

with $Q_{N+1} = \infty$ and the empty sum equal to zero.

**Markovian limit.** If $\Gamma = \mathrm{Exp}(\gamma)$ with $\gamma>0$ and $m\le N$ initial infectives are chosen uniformly, the counts $S_k, I_k$ of susceptibles and infectives of degree $k$ form a continuous-time Markov chain with transitions $(S_k, I_k) \to (S_k - 1, I_k + 1)$ at rate $\tau k S_k \sum_l l I_l$ and $I_k \to I_k - 1$ at rate $\gamma I_k$. For $D$ supported on a finite set of degrees $0,\ldots,L-1$, hold $D,m$ and $\beta = \tau N$ fixed. At each fixed time the expected proportions $\mathbb E[S_k/N]$, $\mathbb E[I_k/N]$ converge as $N \to \infty$ to the solution $(s_k,\iota_k)$ from $(\mathbf d,\mathbf 0)$ of

$$ \frac{ds_k}{dt} = -\beta k s_k \sum_l l\, \iota_l, \qquad \frac{d\iota_k}{dt} = \beta k s_k \sum_l l\, \iota_l - \gamma \iota_k. $$

The disease-free state $(\mathbf d, \mathbf 0)$ is an equilibrium. When $r = \beta\, \mathbb E_D[K^2] - \gamma > 0$, it is Lyapunov unstable in the region $s_k,\iota_k\ge 0$, $s_k+\iota_k\le d_k$. The growth rate $r$ is an eigenvalue of the linearisation $J$ at this equilibrium, with $w(Jv)=r w(v)$ for the degree-weighted infective component $w(v)=\sum_k k v_{I,k}$ of each perturbation $v=(v_S,v_I)$.

## Sources

- Thomas House, "Non-Markovian stochastic epidemics in extremely heterogeneous populations", arXiv:1403.2878 (2014), Section 2.1 (Definition 1), Section 2.2 (Definition 2, Theorems 1–2, growth rate), Section 2.3 (Definition 3, Lemma 1, Theorem 3). <https://doi.org/10.48550/arXiv.1403.2878>. Published version: Mathematical Modelling of Natural Phenomena 9(2) (2014), 153–160, <https://doi.org/10.1051/mmnp/20149210>; locators above refer to the arXiv version.
