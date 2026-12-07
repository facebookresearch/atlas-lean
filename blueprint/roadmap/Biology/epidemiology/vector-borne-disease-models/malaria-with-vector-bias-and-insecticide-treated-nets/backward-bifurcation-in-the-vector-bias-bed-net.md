# Backward bifurcation in the vector-bias bed-net malaria model

This page concerns a malaria model with vector bias and insecticide-treated bed nets near the threshold $R_0 = 1$, where endemic equilibria branch off the disease-free equilibrium. It asks whether this bifurcation is backward or forward.

**Model.** Susceptible and infectious humans $S_h, I_h$ and susceptible and infectious mosquitoes $S_v, I_v$ satisfy

$$ \dot S_h = \Lambda_h - \lambda_h S_h - \mu S_h + \delta I_h, \quad \dot I_h = \lambda_h S_h - (\alpha+\mu+\delta) I_h, \quad \dot S_v = \Lambda_v - \lambda_v S_v - \eta S_v, \quad \dot I_v = \lambda_v S_v - \eta I_v, $$

with all parameters positive, forces of infection

$$ \lambda_h = \frac{p_1 \beta\, I_v}{\pi I_h + S_h}, \qquad \lambda_v = \frac{\pi p_2 \beta\, I_h}{\pi I_h + S_h}, $$

vector-bias parameter $\pi = p/q \ge 1$ (ratio of the probabilities $p$ and $q$ that a mosquito bites an infectious versus a susceptible human), and bed-net usage $b \in [0,1]$ entering through $\eta = \eta_{\mathrm{nat}} + \eta_{\mathrm{bn}} b$ and $\beta = \beta_{\max} - b(\beta_{\max} - \beta_{\min})$. Here $\Lambda_h$ and $\Lambda_v$ are the immigration rates of humans and mosquitoes. $\mu$ is the natural death rate of humans, $\alpha$ the disease-induced death rate of humans and $\delta$ the rate at which infectious humans recover to be susceptible. $p_1$ and $p_2$ are the probabilities of transmission from mosquito to human and from human to mosquito, $\beta$ is the transmission rate and $\eta$ the death rate of mosquitoes. $b$ is the proportion of humans who use insecticide-treated bed nets, $\eta_{\mathrm{nat}}$ is the natural and $\eta_{\mathrm{bn}}$ the maximum net-induced death rate of mosquitoes, and $\beta_{\max}$ and $\beta_{\min}$ are the maximum and minimum transmission rates. Write $\alpha_0 = \alpha + \mu + \delta$. The disease-free equilibrium is $E_0 = (\Lambda_h/\mu, 0, \Lambda_v/\eta, 0)$ and the basic reproduction number is

$$ R_0 = \frac{\pi p_1 p_2 \mu \Lambda_v \beta^2}{\Lambda_h \eta^2 \alpha_0}. $$

Let

$$ \Theta = \frac{\alpha + \mu}{\Lambda_h} - \frac{2\pi\mu}{\Lambda_h} - \frac{\alpha_0 \eta}{\beta p_1 \Lambda_v}. $$

**Theorem.** If $\Theta > 0$ the system undergoes a backward bifurcation at $R_0 = 1$ (an unstable endemic branch exists for $R_0$ slightly below $1$); if $\Theta < 0$ the bifurcation is forward.

## Expansion

Taking $p_2$ as bifurcation parameter, the Castillo-Chavez–Song centre manifold theorem gives the normal form $\dot u = a u^2 + \kappa\,\xi u$ with $\kappa > 0$, and an explicit computation yields $a = \frac{2 p_1 \beta \eta}{\eta + \alpha_0}\,\Theta$. Since $\pi \ge 1$, $\alpha = 0$ forces $\Theta < 0$: disease-induced mortality is what makes the backward case possible, while $\pi$ and $b$ move $\Theta$ through the terms $-2\pi\mu/\Lambda_h$ and $-\alpha_0\eta/(\beta p_1 \Lambda_v)$.

## Sources

- Bruno Buonomo, "Analysis of a malaria model with mosquito host choice and bed-net control", arXiv:1311.3209 (2013), Section 3, Theorem 3.1. <https://doi.org/10.48550/arXiv.1311.3209>. Published version: International Journal of Biomathematics 08(06) (2015), article 1550077, <https://doi.org/10.1142/s1793524515500771>; the locator refers to the arXiv version.
