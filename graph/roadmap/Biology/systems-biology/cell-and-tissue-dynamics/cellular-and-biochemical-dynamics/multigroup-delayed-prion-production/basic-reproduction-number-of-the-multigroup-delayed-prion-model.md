# Basic reproduction number of the multigroup delayed prion model

**Model.** Consider $n \ge 2$ neurons. Neuron $i$ carries normal prion protein $x_i(t) \ge 0$ (PrP$^C$) and misfolded prion protein $y_i(t) \ge 0$ (PrP$^{Sc}$), and

$$\frac{dx_i}{dt} = K_i\,\beta\big(y_i(t-T_i)\big) - \mu_i x_i(t) - d\,x_i(t)\Big(y_i(t) + \sum_{j \ne i} \kappa_{ji}\,\alpha_{j\to i}\,y_j(t)\Big),$$

$$\frac{dy_i}{dt} = d\,x_i(t)\Big(y_i(t) + \sum_{j \ne i} \kappa_{ji}\,\alpha_{j\to i}\,y_j(t)\Big) - \alpha_i\,y_i(t), \qquad \alpha_i := \sum_{j \ne i} \alpha_{i\to j},$$

with production rates $K_i > 0$, degradation rates $\mu_i > 0$, conversion rate $d > 0$, delays $T_i \ge 0$, migration (and loss) rates $\alpha_{i\to j} \ge 0$ with $\alpha_i > 0$, cross-neuron interaction factors $\kappa_{ji} \in [0,1]$, and a decreasing production feedback $\beta(y) = 1/(1 + (y/y_c)^p)$ with threshold $y_c > 0$ and Hill exponent $p > 1$. Initial data are $(x_{i0}, \varphi_i) \in \mathbb{R}_+ \times C([-T,0], \mathbb{R}_+)$ with $T = \max_i T_i$. The disease-free equilibrium is

$$E_0 = \Big(\frac{K_1}{\mu_1}, \dots, \frac{K_n}{\mu_n}, 0, \dots, 0\Big).$$

**Proposition.** Let $R_{0i} = d K_i / (\mu_i \alpha_i)$ be the basic reproduction number of the isolated neuron $i$. Let $M$ be the new-infection matrix at $E_0$, with $M_{ii} = d K_i/\mu_i$ and $M_{ij} = d (K_i/\mu_i)\,\kappa_{ji}\,\alpha_{j\to i}$ for $j \ne i$, let $V = \mathrm{diag}(\alpha_i)$, and let $F$ be the $n \times n$ matrix

$$F_{ij} = \begin{cases} R_{0i}, & j = i, \\ \kappa_{ji}\,\alpha_{j\to i}\,R_{0i}, & j \ne i. \end{cases}$$

Then $F$ has nonnegative entries, and the basic reproduction number of the network, the spectral radius $\mathcal{R}_0 = \rho(M V^{-1})$, equals $\rho(F)$.

For $n = 2$ with $\kappa_{12} = \kappa_{21} = \kappa$, $\alpha_{1\to 2} = \alpha_1$, $\alpha_{2\to 1} = \alpha_2$,

$$\mathcal{R}_0 = \frac{R_{01} + R_{02} + \sqrt{(R_{01} - R_{02})^2 + 4\kappa^2\alpha_1\alpha_2 R_{01}R_{02}}}{2}.$$

## Expansion

Statement prerequisites:

- [Basic reproduction number as a spectral radius](../../../../epidemiology/reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Sources

- Mostafa Adimy, Abdennasser Chekroun, Laurent Pujo-Menjouet and Mattia Sensi, "A multigroup approach to delayed prion production", *Discrete and Continuous Dynamical Systems - B* 29 (2024), 2972–2998, <https://doi.org/10.3934/dcdsb.2023209>. Preprint version: arXiv:2307.05524 (2023), Section 2 (two-neuron eigenvalue formula), Section 3 (system and Propositions 1 and 2), <https://doi.org/10.48550/arXiv.2307.05524>.
