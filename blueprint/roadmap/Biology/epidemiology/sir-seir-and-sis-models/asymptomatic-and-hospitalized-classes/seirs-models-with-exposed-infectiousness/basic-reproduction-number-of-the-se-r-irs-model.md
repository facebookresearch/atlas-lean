# Basic reproduction number of the SE(R)IRS model

This page computes the basic reproduction number of the SE(R)IRS model. This is a closed-population epidemic model where exposed individuals transmit at a reduced rate and can recover without becoming infectious. The number is the spectral radius of the next-generation matrix at the disease-free equilibrium.

**Model.** In a closed population of size $n$, susceptibles $S$ become exposed $E$ through contact with infectious individuals $I$ and with exposed individuals, who transmit at a reduced relative rate $\alpha \in [0,1]$. Exposed individuals either become infectious at rate $\sigma$ or recover directly (asymptomatic course) at rate $\delta$; infectious individuals recover at rate $\gamma$; immunity wanes at rate $\omega$:

$$\begin{aligned}
\dot S &= -\beta S(I + \alpha E)/n + \omega R, & \dot E &= \beta S(I + \alpha E)/n - (\sigma + \delta)E,\\
\dot I &= \sigma E - \gamma I, & \dot R &= \delta E + \gamma I - \omega R,
\end{aligned}$$

with all parameters positive. Here $\beta$ is the transmission rate, which is the average rate at which an infectious individual infects susceptibles. $R$ counts the recovered (immune) individuals.

**Next-generation matrices.** The infected compartments are $(E, I)$, and the disease-free equilibrium is $(S,E,I,R) = (n,0,0,0)$. $F$ is the $2\times 2$ matrix of partial derivatives, with respect to $(E, I)$ at the disease-free equilibrium, of the rates at which new infections appear in $E$ and $I$. $V$ is the matrix of partial derivatives, at the same point, of the rates at which individuals move out of and between these compartments by all other means. For a matrix $M$, $\rho(M)$ is its spectral radius, which is the largest modulus of its eigenvalues. The basic reproduction number $\mathfrak R_0$ is the spectral radius $\rho(FV^{-1})$ of the next-generation matrix $FV^{-1}$.

**Proposition.** For the SE(R)IRS model, $F = \begin{pmatrix}\alpha\beta & \beta\\ 0 & 0\end{pmatrix}$ and $V = \begin{pmatrix}\sigma + \delta & 0\\ -\sigma & \gamma\end{pmatrix}$, and the basic reproduction number is

$$\mathfrak R_0 = \left(\frac{\alpha\gamma + \sigma}{\delta + \sigma}\right)\frac{\beta}{\gamma}.$$

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

None.

## Expansion

Reading the formula: an exposed individual spends mean time $1/(\sigma+\delta)$ in $E$, infecting at rate $\alpha\beta$, and with probability $\sigma/(\sigma+\delta)$ becomes infectious and then infects at rate $\beta$ for mean time $1/\gamma$; the sum is $\frac{\beta}{\sigma+\delta}\big(\alpha + \frac{\sigma}{\gamma}\big)$.

## Sources

- Monique Chyba, Taylor Klotz, Yuriy Mileyko and Corey Shanbrom, "A look at endemic equilibria of compartmental epidemiological models and model control via vaccination and mitigation", Mathematics of Control, Signals, and Systems 36 (2023), 297–327, <https://doi.org/10.1007/s00498-023-00365-2>; numbering as in arXiv:2109.01738: Proposition 1.
