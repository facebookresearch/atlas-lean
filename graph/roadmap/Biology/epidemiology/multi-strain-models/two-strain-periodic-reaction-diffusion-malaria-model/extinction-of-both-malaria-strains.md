# Extinction of both malaria strains

This page concerns the periodic two-strain reaction-diffusion malaria model with seasonality and vector-bias. It asks what happens to both strains when the basic reproduction number of each strain is below one.

On a bounded domain $\Omega \subset \mathbb{R}^n$ with smooth boundary and Neumann conditions, let $I_1, I_2$ be humans infected with [the sensitive and the resistant strain](../../treatment-resistance-and-immune-escape/coexistence-of-drug-sensitive-and-resistant-strains/drug-resistant-malaria-transmission-models/two-strain-malaria-model-with-treatment-failure-and-bed-nets.md) and $I_{v1}, I_{v2}$ the correspondingly infected mosquitoes. Total human density is at its stable steady state $N(x)$, a positive continuous function. Total mosquito density is at its globally stable $\omega$-periodic state $M^*(t,x)$, the positive $\omega$-periodic solution of $\partial_t M = D_v\Delta M + \Lambda(t,x) - \eta(t,x)M$ with Neumann conditions. Here $\Lambda$ is the $\omega$-periodic recruitment rate of adult female mosquitoes and $\omega > 0$ is the period.

The constants $D_h, D_v > 0$ are the diffusion coefficients of humans and mosquitoes, and $d$ is the natural death rate of humans. For $i = 1,2$, $\gamma_i > 0$ is the recovery rate of humans from strain $i$. The constant $c_i$ is the transmission probability per bite from a mosquito infectious with strain $i$ to a susceptible human, and $\alpha_i$ is the transmission probability per bite from a human infectious with strain $i$ to a susceptible mosquito.

With vector-bias parameters $p \ge l > 0$ (probabilities that a mosquito picks an infectious, resp. susceptible, human), biting rate $\beta(t,x)$ ($\omega$-periodic), and $Q = p(I_1+I_2) + l(N - I_1 - I_2)$,

$$
\begin{aligned}
\partial_t I_1 &= D_h\Delta I_1 - (d+\gamma_1)I_1 + \frac{c_1\beta\,l\,(N - I_1 - I_2)}{Q}\,I_{v1},\\
\partial_t I_{v1} &= D_v\Delta I_{v1} - \eta I_{v1} + \frac{\alpha_1\beta\,p\,I_1}{Q}\,(M^* - I_{v1} - I_{v2}),\\
\partial_t I_2 &= D_h\Delta I_2 - (d+\gamma_2)I_2 + \frac{c_2\beta\,l\,(N - I_1 - I_2)}{Q}\,I_{v2},\\
\partial_t I_{v2} &= D_v\Delta I_{v2} - \eta I_{v2} + \frac{\alpha_2\beta\,p\,I_2}{Q}\,(M^* - I_{v1} - I_{v2}),
\end{aligned}
$$

where the mosquito death rate $\eta(t,x)$ is $\omega$-periodic. The initial data $(\varphi_1, \varphi_2, \varphi_3, \varphi_4)$ are the initial values of $(I_1, I_{v1}, I_2, I_{v2})$. They range over $X(0)$, the set of quadruples of nonnegative continuous functions on $\bar\Omega$ with $\varphi_1 + \varphi_3 \le N$ and $\varphi_2 + \varphi_4 \le M^*(0,\cdot)$. The disease-free state is $E_0 = (0,0,0,0)$.

For $i = 1,2$, the linearization of the strain-$i$ equations at the disease-free state is

$$\partial_t I_i = D_h\Delta I_i - (d+\gamma_i)I_i + c_i\beta\,I_{vi},\qquad \partial_t I_{vi} = D_v\Delta I_{vi} - \eta I_{vi} + \frac{\alpha_i\beta\,p\,M^*}{lN}\,I_i,$$

with Neumann conditions. Write $\mathbb E = C(\bar\Omega,\mathbb R^2)$. Let $\Psi_i(t,s)$ ($t \ge s$) be the evolution operator on $\mathbb E$ of this linear system without its infection terms. Let $\mathcal F_i(t)(\psi_1,\psi_2) = \big(c_i\beta(t,\cdot)\psi_2,\ \alpha_i\beta(t,\cdot)pM^*(t,\cdot)\psi_1/(lN)\big)$ be its infection terms.

Let $\mathcal R_i = r(\mathcal L_i)$ be the basic reproduction number of strain $i$. Here $r$ is the spectral radius, and $\mathcal L_i$ is the periodic next-generation operator on the space $C_\omega(\mathbb R,\mathbb E)$ of continuous $\omega$-periodic functions from $\mathbb R$ to $\mathbb E$:

$$[\mathcal L_i v](t) = \int_0^\infty \Psi_i(t,t-s)\,\mathcal F_i(t-s)\,v(t-s)\,ds.$$

**Theorem.** If $\mathcal R_1 < 1$ and $\mathcal R_2 < 1$, the disease-free state is globally attractive.

## Depends on

None.

## Proof depends on

- [Single-strain malaria threshold dynamics](single-strain-malaria-threshold-dynamics.md)

## Sources

- Huijie Chu, Zhenguo Bai, "A two-strain reaction-diffusion malaria model with seasonality and vector-bias", arXiv:2201.05559v1 (2022). Section 2 (model (2.3)), Section 3.1 ($\mathcal R_i$, Lemma 3.1), Theorem 4.1 (Section 4.1). <https://doi.org/10.48550/arXiv.2201.05559>. Published version: Zeitschrift für angewandte Mathematik und Physik 74(1) (2023), article 21, <https://doi.org/10.1007/s00033-022-01905-7>; the locator above refers to the arXiv version.
