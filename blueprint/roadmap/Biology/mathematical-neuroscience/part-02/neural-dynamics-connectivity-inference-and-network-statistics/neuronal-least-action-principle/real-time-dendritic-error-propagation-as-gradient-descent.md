# Real-time dendritic error propagation as gradient descent

**Setting.** A network $W$ (arbitrary, possibly recurrent) runs the least-action voltage and error dynamics $\tau\dot u = -u + Wr + e$, $\bar e = \bar r'_{\mathrm{net}}\odot W^{\mathsf T}_{\mathrm{net}}\bar e + \beta\bar e^*$, with Lagrangian $L = E^M + \beta C$, mismatch energy $E^M = \tfrac12\|u - W\bar r\|^2$ and output cost $C = \tfrac12\|u^*_o - u_o\|^2$.

The network has finitely many network and input neurons, $\tau>0$, and a transfer function that is $C^2$ in voltage. Weights range over a nonempty open domain $\Omega$. For each $\beta\ge0$, choose an instantaneous voltage-response branch $u_\beta(W,t)$ differentiable in weights. The free branch satisfies $u_0=W\bar r_0$. At zero nudging the response is right-differentiable in $\beta$, and as $\beta\to\infty$ it converges pointwise to a weight-differentiable clamped branch $u_\infty(W,t)$ whose outputs equal the targets. External inputs and targets are fixed when differentiating weights.

The voltage equation is interpreted weakly on smooth compactly supported test functions. Input rates are represented by differences of measures, and their filtered rates are causal exponential convolutions, encoded as $\rho(u_{\mathrm{in},j}(t))$. Both discounted measure integrals exist at every time; the closed past interval includes atoms at the current time. Unfiltered recurrent rates and dendritic errors are functionals satisfying $r_{\mathrm{net}}=(1+\tau\,d/dt)\bar r_{\mathrm{net}}$ and $e=(1+\tau\,d/dt)\bar e$ weakly. For each finite $\beta\ge0$, voltages, filtered rates and targets are locally integrable. The voltage gradient $g_i=\partial L/\partial u_i$ satisfies the classical equation $\tau\dot g_i=-g_i$; the displayed error recursion is its causal zero-residual case.

Synapses follow the local rule ("postsynaptic dendritic error times low-pass filtered presynaptic rate"), with $\eta\ge0$:

$$
\dot W = \eta\,(u - W\bar r)\,\bar r^{\mathsf T} = \eta\,\bar e\,\bar r^{\mathsf T}.
$$

**Theorem (rt-DeEP).** Along the voltage trajectories, for a trajectory initialized at $t_0=-\infty$ in the sense that $e^{t/\tau}g_i(t)\to0$ as $t\to-\infty$, at every moment $t$:
1. for any $\beta\ge0$, $\bar e\,\bar r^{\mathsf T}=-\dfrac{dL}{dW}$, and $\lim_{\beta\to\infty}\bar e\,\bar r^{\mathsf T}=-\dfrac{dE^M}{dW}$;
2. for weak nudging, $\lim_{\beta\to0^+}\dfrac1\beta\,\bar e\,\bar r^{\mathsf T}=-\dfrac{dC}{dW}$,

where the derivatives are total derivatives through the chosen instantaneous network response: $L$ uses $u_\beta$, the strong-nudging mismatch energy uses $u_\infty$, and the weak-nudging output cost uses $u_0$. They cover both input and recurrent synapses. In the clamped branch the hidden-neuron mismatch-energy gradients vanish, and output voltage derivatives with respect to weights are zero. The local synaptic ODE is therefore equivalent to gradient descent for every nonnegative learning rate while the weights remain in $\Omega$.

For a finite reference time $t_0$, the error-recursion residual equals $g_i(t)=c_i e^{-(t-t_0)/\tau}$, with $c_i=g_i(t_0)$. The finite-time local update has the exact correction
$$
(\bar e\,\bar r^{\mathsf T})_{ij}
=-\frac{dL}{dW_{ij}}
+\sum_k c_k e^{-(t-t_0)/\tau}\frac{\partial u_{\beta,k}}{\partial W_{ij}}.
$$

The statements hold even when the input rates contain delta functions and the targets contain steps, provided the filtering, integrability and response hypotheses above hold. Target values at jumps are included in the chosen response. No classical time differentiability of voltages, input rates or targets is required.

## Expansion

Along a trajectory initialized at $t_0 = -\infty$ the voltages satisfy $\partial L/\partial u = 0$ exactly at every moment $t$ (for finite $t_0$, up to the decaying transient $c_i e^{-(t - t_0)/\tau}$), so by the envelope argument the total derivative of $L$ with respect to $W$ equals the partial derivative, $dL/dW = \partial L/\partial W = -\bar e\,\bar r^{\mathsf T}$. For small $\beta$, $C = \partial L/\partial\beta$ and exchanging the derivatives in $\beta$ and $W$ gives part 2, the equilibrium-propagation limit, now valid in real time because the prospective dynamics keep the network in a moving equilibrium rather than requiring relaxation to a fixed point for each static input. For large $\beta$ outputs are clamped to targets and learning drives every neuron's mismatch to zero; if all mismatches vanish the output cost vanishes too. Thus a rule local in space and time performs gradient descent on a global, time-dependent cost.

Statement prerequisites:

- [Euler–Lagrange dynamics of the neuronal least-action principle](euler-lagrange-dynamics-of-the-neuronal-least-action-principle.md)

## Sources

- W. Senn, D. Dold, A. F. Kungl, B. Ellenberger, J. Jordan, Y. Bengio, J. Sacramento, M. A. Petrovici, "A neuronal least-action principle for real-time learning in cortical circuits", eLife 12 (2024) RP89674, Results (local plasticity at basal synapses), Eq (8), Theorem 1, and Methods (proving Theorem 1), <https://doi.org/10.7554/eLife.89674>, PMCID PMC11661794.
