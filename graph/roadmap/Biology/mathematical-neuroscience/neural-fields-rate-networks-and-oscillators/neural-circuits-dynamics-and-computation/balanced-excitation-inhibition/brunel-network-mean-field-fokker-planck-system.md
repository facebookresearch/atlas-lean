# Delayed mean-field Fokker–Planck system of Brunel's sparse excitatory–inhibitory network

Brunel's model A is a sparse random network of identical excitatory and inhibitory leaky integrate-and-fire neurons with one transmission delay; in the diffusion approximation its population is described by a Fokker–Planck equation whose drift and noise are fed back from the population rate one delay earlier.

**Definition (network, model A).** Fix integers $N_E, N_I \ge 1$ and a connection fraction $0 < \epsilon \le 1$ with $C_E = \epsilon N_E$ and $C_I = \epsilon N_I$ positive integers; write $\gamma = C_I / C_E$. Fix a membrane time constant $\tau > 0$, a threshold $\theta > 0$ and a reset potential $V_r < \theta$, a refractory period $\tau_{rp} \ge 0$, a transmission delay $D > 0$, an efficacy $J > 0$, a relative inhibitory strength $g \ge 0$ and an external rate $\nu_{\mathrm{ext}} \ge 0$. Each of the $N = N_E + N_I$ neurons receives $C_E$ synapses from randomly chosen excitatory neurons of the network, $C_I$ from randomly chosen inhibitory ones, and $C_{\mathrm{ext}} = C_E$ external excitatory synapses, each driven by an independent [Poisson process](../../../../../Probability/point-processes/poisson-processes/is-poisson-process.md) of rate $\nu_{\mathrm{ext}}$. The depolarization $V_i$ of neuron $i$ obeys

$$
\tau \dot V_i(t) = -V_i(t) + \tau \sum_j J_{ij} \sum_k \delta\big(t - t_j^k - D\big),
$$

where $t_j^k$ is the $k$-th spike time of the neuron behind synapse $j$ and $J_{ij} = J$ for excitatory (recurrent or external) synapses and $J_{ij} = -gJ$ for inhibitory ones. When $V_i$ reaches $\theta$ the neuron emits a spike, and $V_i$ is reset to $V_r$ after the refractory period $\tau_{rp}$, during which it ignores its input. The external rate is measured against $\nu_{\mathrm{thr}} = \theta / (C_E J \tau)$, the external rate at which the mean input alone reaches threshold.

**Definition (mean-field system).** For a locally integrable rate $\nu \colon \mathbb{R} \to [0, \infty)$, set

$$
\mu(t) = C_E J \tau \big[(1 - \gamma g)\, \nu(t - D) + \nu_{\mathrm{ext}}\big], \qquad \sigma^2(t) = C_E J^2 \tau \big[(1 + \gamma g^2)\, \nu(t - D) + \nu_{\mathrm{ext}}\big].
$$

The mean-field system of the network is the following problem, posed at every time $t \in \mathbb{R}$, for such a rate $\nu$ with $\sigma^2(t) > 0$ for every $t$ (automatic when $\nu_{\mathrm{ext}} > 0$) and a density $P \colon (-\infty, \theta] \times \mathbb{R} \to [0, \infty)$ that is continuous, continuously differentiable in $t$ and twice continuously differentiable in $V$ on $\{V < \theta,\ V \ne V_r\}$, with one-sided $V$-derivatives at $V = V_r$ and a left $V$-derivative at $V = \theta$ (the time set and this regularity class are this page's choices; the source leaves them implicit):

1. on $V < V_r$ and on $V_r < V < \theta$, the Fokker–Planck equation

    $$
    \tau \frac{\partial P}{\partial t} = \frac{\sigma^2(t)}{2} \frac{\partial^2 P}{\partial V^2} + \frac{\partial}{\partial V}\big[(V - \mu(t))\, P\big],
    $$

    equivalently $\partial_t P = -\partial_V S$ with probability current $S = -\frac{\sigma^2(t)}{2\tau} \partial_V P - \frac{V - \mu(t)}{\tau} P$;
2. at threshold, $P(\theta, t) = 0$ and $\nu(t) = S(\theta, t)$, that is $\partial_V P(\theta, t) = -2 \nu(t) \tau / \sigma^2(t)$;
3. at reset, $P$ is continuous and $\partial_V P(V_r^+, t) - \partial_V P(V_r^-, t) = -2 \nu(t - \tau_{rp}) \tau / \sigma^2(t)$, the current jump $S(V_r^+, t) - S(V_r^-, t) = \nu(t - \tau_{rp})$ of neurons leaving the refractory state;
4. $P(V, t) \to 0$ and $V P(V, t) \to 0$ as $V \to -\infty$;
5. normalization, $\int_{-\infty}^{\theta} P(V, t)\, dV + p_r(t) = 1$, where $p_r(t) = \int_{t - \tau_{rp}}^{t} \nu(u)\, du$ is the fraction of refractory neurons.

A solution is *asynchronous* when $\nu$ is constant in time and *synchronous* otherwise. The definition is the system itself; it makes no claim about the spiking network.

## Depends on

- [Poisson process](../../../../../Probability/point-processes/poisson-processes/is-poisson-process.md)
- [Fokker–Planck equation for a population of leaky integrate-and-fire neurons](../../../fokker-planck-population-density-of-integrate-and-fire-neurons/fokker-planck-equation-for-a-population-of-leaky-integrate-and-fire-neurons.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. The source obtains this system from the network when each neuron receives many inputs per time $\tau$, each small compared with the threshold ($J \ll \theta$), so that the input is a mean plus Gaussian white noise of variance $\sigma^2$, when correlations between the inputs of different neurons are neglected in the sparse limit $C_E / N_E \to 0$, and when $P$ is read as the histogram of the depolarizations in the limit $N \to \infty$ (Brunel 2000, Sec. 3, Eqs. (3)–(6)). With different excitatory and inhibitory parameters (model B: time constants $\tau_E, \tau_I$, efficacies $J_E, J_I$, relative strengths $g_E, g_I$, external rates $\nu_{E,\mathrm{ext}}, \nu_{I,\mathrm{ext}}$ and four delays $D_{ab}$), each population $a \in \{E, I\}$ has its own density $P_a$ obeying the same Fokker–Planck equation with time constant $\tau_a$, drift $\mu_a = C_E J_a \tau_a[\nu_{a,\mathrm{ext}} + \nu_E(t - D_{aE}) - \gamma g_a \nu_I(t - D_{aI})]$ and variance $\sigma_a^2 = C_E J_a^2 \tau_a[\nu_{a,\mathrm{ext}} + \nu_E(t - D_{aE}) + \gamma g_a^2 \nu_I(t - D_{aI})]$, and the same boundary and normalization conditions (Brunel 2000, Sec. 2 and Sec. 3, Eqs. (13)–(18)). The source's numerical work uses $N_E = 0.8 N$, $N_I = 0.2 N$ (so $\gamma = 0.25$), $\tau = 20$ ms, $\theta = 20$ mV, $V_r = 10$ mV and $\tau_{rp} = 2$ ms (Sec. 2).

## Sources

- N. Brunel, "Dynamics of sparsely connected networks of excitatory and inhibitory spiking neurons", *Journal of Computational Neuroscience* 8(3) (2000), 183–208, Sec. 2 (the network, Eqs. (1)–(2)) and Sec. 3 (the mean-field system, Eqs. (3)–(12)), <https://doi.org/10.1023/A:1008925309027>; author's copy: <http://webhome.phy.duke.edu/~nb170/pdfs/brunel00JCNS.pdf>.
