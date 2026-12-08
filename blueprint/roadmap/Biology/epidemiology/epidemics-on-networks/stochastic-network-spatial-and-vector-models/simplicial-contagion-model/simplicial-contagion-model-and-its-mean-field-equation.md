# Simplicial contagion model and its mean-field equation

Let $\mathcal{K}$ be a simplicial complex on $N$ vertices: a family of simplices (subsets of vertices) closed under taking subsets, an $\omega$-simplex having $\omega + 1$ vertices. Each vertex $i$ carries a state $x_i(t) \in \{0, 1\}$ (susceptible or infectious). The **simplicial contagion model of order $D$** ($1 \le D \le N - 1$) has infection probabilities $\beta_1, \dots, \beta_D \in [0, 1]$ and a recovery probability $\mu \in (0, 1]$ per unit time:

- for every $\omega$-simplex $\sigma$ with $1 \le \omega \le D$ containing a susceptible vertex $i$ whose other $\omega$ vertices are all infectious, $i$ becomes infectious through $\sigma$ with probability $\beta_\omega$ (the process $\mathrm{Simp}(S, \omega I) \to \mathrm{Simp}((\omega + 1) I)$);
- every infectious vertex recovers with probability $\mu$ (the process $I \to S$).

Because all faces of a simplex belong to $\mathcal{K}$, a simplex in which only $p < \omega$ of the other vertices are infectious still transmits through its $p$-dimensional faces. For $D = 1$ only links transmit and the model is the SIS model on the graph of 1-simplices; for $D = 2$ one writes $\beta = \beta_1$ and $\beta_\Delta = \beta_2$.

**Mean-field equation.** Let $k_\omega(i)$ be the generalized degree of vertex $i$ (the number of $\omega$-simplices containing $i$) and $\langle k_\omega \rangle = \frac1N \sum_i k_\omega(i)$ its average. For a configuration $x \in \{0,1\}^N$, let $\bar x = \frac1N \sum_i x_i$ be its infectious density and

$$\Phi(x) = \frac1N \sum_i \Big( \sum_\sigma p_i(\sigma) - q_i \Big)$$

its microscopic drift, where $p_i(\sigma) = \beta_\omega$ when $\sigma$ is an $\omega$-simplex with $1 \le \omega \le D$ containing $i$, $i$ is susceptible and the other $\omega$ vertices of $\sigma$ are infectious, $p_i(\sigma) = 0$ otherwise, and $q_i = \mu$ if $i$ is infectious and $q_i = 0$ otherwise. Let $\rho : \mathbb R \to \mathbb R$ take values in $[0,1]$ at every $t \ge 0$, and for $t \ge 0$ let $P_t$ be the product law on configurations under which the states of distinct vertices are independent and each vertex is infectious with probability $\rho(t)$ (homogeneous mixing). The page assumes, for this statement, that for every $t \ge 0$ the function $\rho$ is differentiable at $t$ with derivative $\mathbb E_{P_t}[\Phi]$, the expected microscopic drift. Then, for every $t \ge 0$, $\mathbb E_{P_t}[\bar x] = \rho(t)$ and

$$\rho'(t) = -\mu \rho(t) + \sum_{\omega = 1}^{D} \beta_\omega \langle k_\omega \rangle \, \rho(t)^{\omega} (1 - \rho(t)) .$$

For $D = 1$, write $a = \beta_1 \langle k_1 \rangle$ and $f(r) = -\mu r + a r (1 - r)$. Then $(1 - \rho, \rho)$ solves the SIS system with transmission rate $a$, recovery rate $\mu$ and population size $1$; $f(0) = 0$; if $a \ne 0$, then $f(r) = 0$ exactly when $r = 0$ or $r = 1 - \mu / a$; for $r \in (0, 1]$, $f(r) = 0$ exactly when $\mu < a$ and $r = 1 - \mu / a$; $f'(0) = a - \mu$, which is positive exactly when $a / \mu > 1$ and zero exactly when $a / \mu = 1$; and $1 - \mu / b \to 0$ as $b \to \mu$ from above.

## Remarks

**The source's version.** I. Iacopini, G. Petri, A. Barrat and V. Latora (2019), Results, "Mean field approach": "we consider a mean field (MF) description of the SCM, under a homogeneous mixing hypothesis" and "we assume the independence between the states $x_i(t)$ and $x_j(t)$ $\forall i,j\in V$, and we write an MF expression for the temporal evolution of the density of infected nodes $\rho(t)$ as:", followed by its Eq. (1), the displayed equation above with $\rho(t)$ as the density.

The source leaves implicit that the derivative of the density equals the expected microscopic drift under the product law.

**The source's claims beyond the statement above.** "With this approximation we assume that the local connectivity of the nodes is well described by globally averaged properties, such as the average generalized degree." "We can immediately check that in the case $D = 1$ we recover the standard MF equation for the SIS model" and "The transition between these two regimes is continuous at $\beta\langle k\rangle/\mu = 1$."

## Sources

- I. Iacopini, G. Petri, A. Barrat and V. Latora, "Simplicial models of social contagion", Nature Communications 10 (2019), Results ("The contagion model", "Mean field approach"), Eq. (1), <https://doi.org/10.1038/s41467-019-10431-6> (PMC6554271).
