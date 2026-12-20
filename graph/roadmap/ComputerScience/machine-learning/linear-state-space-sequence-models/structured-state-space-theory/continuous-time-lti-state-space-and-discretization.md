# Continuous-time LTI state-space models and bilinear discretization

A continuous-time linear time-invariant state-space model $\dot{x} = Ax + Bu, y = Cx$ is discretized at step $\Delta > 0$ into a discrete state-space recurrence via the bilinear (Tustin) transform.

Let $N \ge 1$ be the hidden state dimension, and let $A \in \mathbb{C}^{N \times N}$, $B \in \mathbb{C}^{N \times 1}$, and $C \in \mathbb{C}^{1 \times N}$.

A **continuous-time scalar-input linear time-invariant (LTI) state-space model** maps a locally integrable input signal $u : [0, \infty) \to \mathbb{C}$ to a state trajectory $x : [0, \infty) \to \mathbb{C}^N$ and output $y : [0, \infty) \to \mathbb{C}$ via

$$
\dot{x}(t) = A x(t) + B u(t), \qquad y(t) = C x(t), \qquad x(0) = 0.
$$

Given a step size $\Delta > 0$ such that $I_N - \frac{\Delta}{2} A$ is invertible, the **bilinear (Tustin / trapezoidal) discretization** approximates $\dot{x}$ by the trapezoidal rule $(x_k - x_{k-1}) / \Delta = A \frac{x_k + x_{k-1}}{2} + B u_k$, defining the discrete state-space parameters $(\bar{A}, \bar{B}, \bar{C})$:

$$
\bar{A} = \left(I_N - \frac{\Delta}{2} A\right)^{-1} \left(I_N + \frac{\Delta}{2} A\right), \qquad \bar{B} = \left(I_N - \frac{\Delta}{2} A\right)^{-1} \Delta B, \qquad \bar{C} = C,
$$

yielding the discrete-time recurrence $x_k = \bar{A} x_{k-1} + \bar{B} u_k$, $y_k = \bar{C} x_k$. (For zero-order-hold discretization of continuous-time LTI systems, see the sampled-data systems control-theory page.)

## Depends on

- [A state-space layer with fixed parameters is a semiseparable matrix](../ssm-matrix-form.md)
- [Time-invariant state-space layers are lower-triangular Toeplitz matrices](../lti-ssm-eq-lower-toeplitz.md)
- [Zero-order-hold sampling of a linear time-invariant system](../../../../Analysis/control-theory/transfer-functions-and-feedback/sampled-data-systems/zero-order-hold-sampled-system.md)

## Proof depends on

- [A state-space layer with fixed parameters is a semiseparable matrix](../ssm-matrix-form.md)
- [Time-invariant state-space layers are lower-triangular Toeplitz matrices](../lti-ssm-eq-lower-toeplitz.md)
- [Zero-order-hold sampling of a linear time-invariant system](../../../../Analysis/control-theory/transfer-functions-and-feedback/sampled-data-systems/zero-order-hold-sampled-system.md)

## Sources

- A. Gu, K. Goel, and C. Ré, *Efficiently modeling long sequences with structured state spaces*, Tenth International Conference on Learning Representations (ICLR 2022), Section 2.3 (bilinear discretization). <https://openreview.net/forum?id=uYLFoz1vlAC>
- A. Gu, T. Dao, S. Ermon, A. Rudra, and C. Ré, *HiPPO: recurrent memory with optimal polynomial projections*, Advances in Neural Information Processing Systems 33 (NeurIPS 2020), Appendix B.3. <https://proceedings.neurips.cc/paper/2020/hash/102f0bb6efb3a6128a3c750dd16729be-Abstract.html>
