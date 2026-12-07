# Single-strain malaria threshold dynamics

This page concerns the single-strain subsystem of the periodic two-strain reaction-diffusion malaria model with seasonality and vector-bias. It asks how the long-time behaviour of one strain alone depends on the basic reproduction number of that strain.

On a bounded domain $\Omega \subset \mathbb{R}^n$ with smooth boundary and Neumann conditions, let $I_i$ be humans infected with strain $i$ ($i = 1$ sensitive, $i = 2$ resistant) and $I_{vi}$ the correspondingly infected mosquitoes. Total human density is at its stable steady state $N(x)$, a positive continuous function. Total mosquito density is at its globally stable $\omega$-periodic state $M^*(t,x)$, the positive $\omega$-periodic solution of $\partial_t M = D_v\Delta M + \Lambda(t,x) - \eta(t,x)M$ with Neumann conditions. Here $\Lambda$ is the $\omega$-periodic recruitment rate of adult female mosquitoes and $\omega > 0$ is the period.

The constants $D_h, D_v > 0$ are the diffusion coefficients of humans and mosquitoes, and $d$ is the natural death rate of humans. The constant $\gamma_i > 0$ is the recovery rate of humans from strain $i$. The constant $c_i$ is the transmission probability per bite from a mosquito infectious with strain $i$ to a susceptible human, and $\alpha_i$ is the transmission probability per bite from a human infectious with strain $i$ to a susceptible mosquito. The vector-bias parameters $p \ge l > 0$ are the probabilities that a mosquito picks an infectious, resp. susceptible, human. The biting rate $\beta(t,x)$ and the mosquito death rate $\eta(t,x)$ are $\omega$-periodic.

The strain-$i$ subsystem is the two-strain model with the infected classes of the other strain set to zero:

$$
\begin{aligned}
\partial_t I_i &= D_h\Delta I_i - (d+\gamma_i)I_i + \frac{c_i\beta\,l\,(N - I_i)}{pI_i + l(N - I_i)}\,I_{vi},\\
\partial_t I_{vi} &= D_v\Delta I_{vi} - \eta I_{vi} + \frac{\alpha_i\beta\,p\,I_i}{pI_i + l(N - I_i)}\,(M^* - I_{vi}),
\end{aligned}
$$

with Neumann conditions. Its initial data range over $E(0)$. This is the set of pairs $(\psi_1,\psi_2)$ of continuous functions on $\bar\Omega$ with $0 \le \psi_1 \le N$ and $0 \le \psi_2 \le M^*(0,\cdot)$. The disease-free state is $(0,0)$, and nonzero initial data are the elements of $E(0)$ other than $(0,0)$.

The linearization of the strain-$i$ subsystem at $(0,0)$ is

$$\partial_t I_i = D_h\Delta I_i - (d+\gamma_i)I_i + c_i\beta\,I_{vi},\qquad \partial_t I_{vi} = D_v\Delta I_{vi} - \eta I_{vi} + \frac{\alpha_i\beta\,p\,M^*}{lN}\,I_i,$$

with Neumann conditions. Write $\mathbb E = C(\bar\Omega,\mathbb R^2)$. Let $\Psi_i(t,s)$ ($t \ge s$) be the evolution operator on $\mathbb E$ of this linear system without its infection terms. Let $\mathcal F_i(t)(\psi_1,\psi_2) = \big(c_i\beta(t,\cdot)\psi_2,\ \alpha_i\beta(t,\cdot)pM^*(t,\cdot)\psi_1/(lN)\big)$ be its infection terms.

Let $\mathcal R_i = r(\mathcal L_i)$ be the basic reproduction number of strain $i$. Here $r$ is the spectral radius, and $\mathcal L_i$ is the periodic next-generation operator on the space $C_\omega(\mathbb R,\mathbb E)$ of continuous $\omega$-periodic functions from $\mathbb R$ to $\mathbb E$:

$$[\mathcal L_i v](t) = \int_0^\infty \Psi_i(t,t-s)\,\mathcal F_i(t-s)\,v(t-s)\,ds.$$

**Theorem.** If $\mathcal R_i \le 1$, the disease-free state of the strain-$i$ subsystem is globally asymptotically stable; if $\mathcal R_i > 1$, there is a unique positive $\omega$-periodic solution $(I_i^*, I_{vi}^*)$, globally asymptotically stable for nonzero initial data.

## Expansion

The single-strain subsystem is cooperative and subhomogeneous on the order interval bounded by $(N, M^*)$. So the theory of monotone periodic semiflows gives the threshold dichotomy.

## Sources

- Huijie Chu, Zhenguo Bai, "A two-strain reaction-diffusion malaria model with seasonality and vector-bias", arXiv (2022). Theorem 3.1 (Section 3). <https://doi.org/10.48550/arXiv.2201.05559>. Published version: Zeitschrift für angewandte Mathematik und Physik 74(1) (2023), article 21, <https://doi.org/10.1007/s00033-022-01905-7>; the locator above refers to the arXiv version.
