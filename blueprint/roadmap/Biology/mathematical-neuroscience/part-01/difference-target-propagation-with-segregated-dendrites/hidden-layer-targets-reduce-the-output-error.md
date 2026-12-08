# Hidden-layer targets reduce the output error

This page concerns learning in a spiking network whose hidden neurons receive output feedback on segregated apical dendrites. It asks whether moving the hidden layer to a difference-target-propagation target also moves the output layer toward its own target.

**Setting.** A network has a hidden layer of three-compartment neurons (soma, basal dendrites receiving feedforward input, and apical dendrites receiving feedback through fixed random weights $Y$) and an output layer of two-compartment neurons receiving the hidden spikes through weights $W^1$ with biases $b^1$. Learning alternates a **forward phase** (input only) and a **target phase** (output neurons additionally driven by a teaching current). Write $\bar\phi^{0f}$ for the time-averaged hidden firing rates in the forward phase, $\bar\phi^{1f}, \bar\phi^{1t}$ for the output rates in the two phases, and set the output target $\phi^{1*} = \bar\phi^{1t}$. Let $\sigma$ be a differentiable sigmoid, $\phi_{\max}$ the maximal rate, $k_d$ a dendrite-to-soma gain, and

$$\beta(u) = \phi_{\max}\,\sigma\big(k_d(W^1u + b^1)\big), \qquad \gamma(u) = \sigma(Yu),$$

the forward map from hidden rates to output rates and the feedback map from output rates to apical plateau potentials. The difference-target-propagation target for the hidden layer is

$$\tilde\phi^{0*} = \bar\phi^{0f} + \gamma(\bar\phi^{1t}) - \gamma\big(\beta(\bar\phi^{0f})\big).$$

The **plateau potentials** $\alpha^f, \alpha^t$ are $\sigma$ of the apical voltage averaged at the end of each phase; the model uses the hidden targets $\phi^{0*} = \bar\phi^{0f} + \alpha^t - \alpha^f$.

The expected forward-phase output drive $\phi_{\max}\sigma(\mathbb E[\bar V^{1f}])$, where $\bar V^{1f}$ is the time-averaged somatic voltage of the output units in the forward phase, is taken equal to $\beta(\bar\phi^{0f})$. This rests on the assumption $\bar V^{1f} \approx k_d\bar V^{1bf}$, with $\bar V^{1bf}$ the time-averaged basal voltage of the output units in the forward phase, together with [Filtered Poisson spike averages track the rate](filtered-poisson-spike-averages-track-the-rate.md): then $\mathbb E[\bar V^{1f}] \approx k_d\big(W^1\,\mathbb E[\bar s^{0f}] + b^1\big) \approx k_d(W^1\bar\phi^{0f} + b^1)$, where $\bar s^{0f}$ is the forward-phase window average of the hidden spike trains filtered by the synaptic kernel. (The source's proof writes $\beta(u) = \phi_{\max}\sigma(k_dW^1u)$, i.e. sets $b^1 = 0$; the bias changes neither the form of $J_\beta$ nor the Theorem.) Below, $I$ is the identity matrix and $\|\cdot\|_2$ the Euclidean norm.

**Theorem.** Let $e = \phi^{1*} - \beta(\bar\phi^{0f})$ and let $J_\beta, J_\gamma$ be the Jacobians of $\beta$ at $\bar\phi^{0f}$ and of $\gamma$ at $\beta(\bar\phi^{0f})$. If the largest eigenvalue $\mu$ of $(I - J_\beta J_\gamma)^{\top}(I - J_\beta J_\gamma)$ is less than $1$ and $\|e\|$ is sufficiently small, then

$$\big\|\phi^{1*} - \beta(\tilde\phi^{0*})\big\|_2^2 \ \le\ \|e\|_2^2 ,$$

with strict inequality when $e \neq 0$: moving the hidden layer to its target moves the output closer to its target.

## Expansion

By Taylor expansion, $\tilde\phi^{0*} = \bar\phi^{0f} + J_\gamma e + o(\|e\|)$, and then $\beta(\tilde\phi^{0*}) = \beta(\bar\phi^{0f}) + J_\beta J_\gamma e + o(\|e\|)$, so $\phi^{1*} - \beta(\tilde\phi^{0*}) = (I - J_\beta J_\gamma)e + o(\|e\|)$. Its squared norm is at most $\mu\|e\|^2 + o(\|e\|^2)$, which is below $\|e\|^2$ once the remainder is smaller than $(1-\mu)\|e\|^2$. The condition on $\mu$ is not guaranteed a priori; in simulations the feedforward weights come to satisfy it during the first training epoch, much as feedforward weights align with fixed random feedback in feedback alignment. Since $\alpha^f \approx \gamma(\bar\phi^{1f}) \approx \gamma(\beta(\bar\phi^{0f}))$ and $\alpha^t \approx \gamma(\bar\phi^{1t})$ in the linear regime of $\sigma$, the plateau-based target $\phi^{0*}$ approximates $\tilde\phi^{0*}$ using only quantities local to each hidden neuron.

## Sources

- J. Guerguiev, T. P. Lillicrap, B. A. Richards, "Towards deep learning with segregated dendrites", eLife (2017), Materials and methods: Proofs, Theorem 1 and its proof, <https://doi.org/10.7554/eLife.22901>, PMCID PMC5716677.
