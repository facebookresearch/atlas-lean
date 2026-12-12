# Sherman-Rinzel-Keizer channel-sharing theorem for islet bursting

In the Sherman-Rinzel-Keizer model of a coupled beta-cell cluster sharing $M$ stochastic potassium channels, the stochastic hybrid dynamics converge to the deterministic bursting model as $M\to\infty$, with Gaussian $M^{-1/2}$ fluctuations for matched initial states; in the source's simulations small clusters lose regular bursting.

Let an isopotential cluster of $n$ cells with $N$ channels each be modelled, with $M=nN$, by the hybrid state $X_M=(V_M,y_M,o_M)$: between jumps $(\dot V_M,\dot y_M)=F(V_M,y_M,o_M)$, where $y_M$ collects the slow deterministic variables, and the open proportion $o_M\in\{0,\frac1M,\dots,1\}$ jumps by $\pm\frac1M$ at rates $M(1-o_M)\alpha(V_M)$ and $Mo_M\beta(V_M)$. Assume $F,\alpha,\beta$ are $C^1$ and that a compact box $K$ is invariant for $(V,y)$ for every $o\in[0,1]$, so the state is bounded uniformly in $M$. Let $X=(V,y,o)$ solve the deterministic model with $\dot o=(1-o)\alpha(V)-o\beta(V)$ from $X_0=(V_0,y_0,o_0)$, and assume it bursts. Fix $T>0$.

**Theorem (fluid limit theorems for stochastic hybrid models; cluster model of Sherman, Rinzel and Keizer, 1988).** Under the hypotheses above, if $X_M(0)\to X_0$ in probability then

$$
\sup_{0\le t\le T}\|X_M(t)-X(t)\|\to0\quad\text{in probability as }M\to\infty .
$$

If moreover $X_M(0)=X_0$ for every $M$ with $Mo_0\in\mathbb Z$, then along such $M$ the process $\sqrt M(X_M-X)$ converges in law on $[0,T]$ to the Gaussian process $Z$, $Z(0)=0$, solving the linearization along $X$ driven by the channel noise. In the source's simulations small clusters do not burst regularly.

## Depends on

None.

## Proof depends on

- [Fluid limit and central limit theorems for stochastic hybrid neuron models with ion channels](../../../mathematical-neuroscience/spiking-neurons-coding-learning-and-control/single-neuron-dynamics-and-excitability/fluid-limits-of-stochastic-ion-channel-models/fluid-limit-and-central-limit-theorems-for-stochastic-hybrid-neuron-models.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The Sherman-Rinzel-Keizer cluster as a stochastic hybrid system: smooth deterministic dynamics of voltage and slow variables between jumps of the open-channel proportion
2. Verification of the hypotheses of the fluid-limit theorem for stochastic hybrid models: smooth drift and rates and a uniform finite-horizon state bound
3. Law of large numbers and central limit theorem with identical initial conditions, and the source's simulations of small clusters

## Sources

- [A. Sherman, J. Rinzel and J. Keizer, *Emergence of organized bursting in clusters of pancreatic beta-cells by channel sharing*, Biophys. J. 54 (1988), 411-425](https://doi.org/10.1016/S0006-3495(88)82975-8)
