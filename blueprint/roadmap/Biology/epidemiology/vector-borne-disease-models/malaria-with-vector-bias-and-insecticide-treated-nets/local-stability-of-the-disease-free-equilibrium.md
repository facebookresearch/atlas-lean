# Local stability of the disease-free equilibrium in the vector-bias bed-net malaria model

This page concerns a malaria model with vector bias, in which mosquitoes prefer to bite infectious humans, and with insecticide-treated bed nets. It asks when the disease-free equilibrium, the state with no infection, is locally stable, in terms of the basic reproduction number $R_0$.

**Model.** Susceptible and infectious humans $S_h, I_h$ and susceptible and infectious mosquitoes $S_v, I_v$ satisfy

$$ \dot S_h = \Lambda_h - \lambda_h S_h - \mu S_h + \delta I_h, \quad \dot I_h = \lambda_h S_h - (\alpha+\mu+\delta) I_h, \quad \dot S_v = \Lambda_v - \lambda_v S_v - \eta S_v, \quad \dot I_v = \lambda_v S_v - \eta I_v, $$

with all parameters positive, forces of infection

$$ \lambda_h = \frac{p_1 \beta\, I_v}{\pi I_h + S_h}, \qquad \lambda_v = \frac{\pi p_2 \beta\, I_h}{\pi I_h + S_h}, $$

vector-bias parameter $\pi = p/q \ge 1$ (ratio of the probabilities $p$ and $q$ that a mosquito bites an infectious versus a susceptible human), and bed-net usage $b \in [0,1]$ entering through $\eta = \eta_{\mathrm{nat}} + \eta_{\mathrm{bn}} b$ and $\beta = \beta_{\max} - b(\beta_{\max} - \beta_{\min})$. Here $\Lambda_h$ and $\Lambda_v$ are the immigration rates of humans and mosquitoes. $\mu$ is the natural death rate of humans, $\alpha$ the disease-induced death rate of humans and $\delta$ the rate at which infectious humans recover to be susceptible. $p_1$ and $p_2$ are the probabilities of transmission from mosquito to human and from human to mosquito, $\beta$ is the transmission rate and $\eta$ the death rate of mosquitoes. $b$ is the proportion of humans who use insecticide-treated bed nets, $\eta_{\mathrm{nat}}$ is the natural and $\eta_{\mathrm{bn}}$ the maximum net-induced death rate of mosquitoes, and $\beta_{\max}$ and $\beta_{\min}$ are the maximum and minimum transmission rates. Write $\alpha_0 = \alpha + \mu + \delta$. The disease-free equilibrium is $E_0 = (\Lambda_h/\mu, 0, \Lambda_v/\eta, 0)$ and the basic reproduction number is

$$ R_0 = \frac{\pi p_1 p_2 \mu \Lambda_v \beta^2}{\Lambda_h \eta^2 \alpha_0}. $$

**Theorem.** $E_0$ is locally asymptotically stable if $R_0 < 1$ and unstable if $R_0 > 1$.

## Expansion

At $E_0$ the Jacobian has eigenvalues $-\mu$, $-\eta$ and those of the $2\times2$ block $\begin{pmatrix} -\alpha_0 & p_1\beta \\ \varphi & -\eta\end{pmatrix}$ with $\varphi = \pi p_2 \beta \mu \Lambda_v/(\eta \Lambda_h)$; its trace is negative and its determinant equals $\alpha_0 \eta (1 - R_0)$.

## Sources

- Bruno Buonomo, "Analysis of a malaria model with mosquito host choice and bed-net control", arXiv:1311.3209 (2013), Section 2, Theorem 2.1. <https://doi.org/10.48550/arXiv.1311.3209>. Published version: International Journal of Biomathematics 08(06) (2015), article 1550077, <https://doi.org/10.1142/s1793524515500771>; the locator refers to the arXiv version.
