# Lestas–Vinnicombe–Paulsson quartic-root fluctuation bound

This node covers the fundamental information-theoretic control bound of I. Lestas, G. Vinnicombe, and J. Paulsson (2010) on the suppression of stochastic fluctuations in intracellular biochemical networks. Consider a regulated molecular species $X_1$ with birth rate $u(t)$ (an arbitrary causal functional of the entire past history of a signaling species $X_2$ that is produced at rate $f(X_1)$ and degraded at rate $X_2 / \tau_2$) and linear degradation at rate $X_1 / \tau_1$, with stationary means $\langle x_1 \rangle, \langle x_2 \rangle$ and $N_2 = \langle x_2 \rangle (\tau_1 / \tau_2)$ signaling events per $X_1$ lifetime. Combining rate-distortion theory with the mutual-information capacity of the Poisson point-process channel $X_1 \to X_2$, and describing the $X_1$ dynamics by a continuous stochastic differential equation while keeping the signalling and control events discrete, Lestas, Vinnicombe, and Paulsson derived that for *any* causal control law $u(\cdot)$ (linear or nonlinear, arbitrarily complex), the relative standard deviation of $X_1$ obeys the universal lower bound

$$
\frac{\sigma_{x_1}}{\langle x_1 \rangle} \ge \frac{1}{\sqrt{\langle x_1 \rangle\,\left(\dfrac{1}{2} + \dfrac{1}{2}\sqrt{1 + \dfrac{4 N_2}{\langle x_1 \rangle}}\right)}}
$$

(scaling as $\Omega(N_2^{-1/4})$ when $N_2 \gg \langle x_1 \rangle$, so halving noise requires at least a sixteen-fold increase in signaling-molecule turnover).

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Formulation of the coupled Poisson counting-process feedback channel $X_1 \to X_2 \to u$ with arbitrary causal controller $u(X_2^{[0,t]})$.
2. Information bound for the signalling channel, as Lestas, Vinnicombe, and Paulsson argue (Box 1 and Supplementary Information): by Pinsker's nonanticipatory epsilon entropy, a limited mutual information $I(X_1; X_2)$, that is, a limited Shannon capacity of the point-process (Poisson) channel from $X_1$ to the $X_2$ event history, bounds below the mean squared error of any causal estimate of $X_1$ from that history; since feedback does not increase the capacity of this channel, the bound applies to arbitrary control laws, and the capacity is finite when the signalling rate $f(x_1)$ is bounded.
3. Rate-distortion / causal filtering lower bound on $\operatorname{Var}(X_1) / \langle X_1 \rangle^2$ proving the exact quartic-root scaling $\sigma / \mu = \Omega(N_{\text{events}}^{-1/4})$.

## Sources

- I. Lestas, G. Vinnicombe, and J. Paulsson, "Fundamental limits on the suppression of molecular fluctuations", *Nature* 467 (2010), 174–178.
