# Band-pass frequency tuning of a facilitating–depressing synapse

In the continuous mean-field Tsodyks–Markram approximation with both facilitation and depression, steady-state per-spike synaptic efficacy exhibits a unique interior band-pass peak if and only if facilitation dominates depression at low rates.

**Theorem.** Consider the continuous mean-field steady-state equations of a Tsodyks–Markram synapse with $U \in (0, 1)$, $\tau_F > 0$, $\tau_D > 0$, and $A > 0$ driven at rate $f \ge 0$:

$$
u_{\mathrm{mf}}(f) = \frac{U(1 + f\tau_F)}{1 + U f\tau_F}, \qquad x_{\mathrm{mf}}(f) = \frac{1}{1 + u_{\mathrm{mf}}(f)\, f\tau_D},
$$

giving per-spike efficacy

$$
E_{\mathrm{mf}}(f) = A\, u_{\mathrm{mf}}(f)\, x_{\mathrm{mf}}(f) = \frac{A U(1 + f\tau_F)}{1 + U f(\tau_F + \tau_D) + U f^2 \tau_F \tau_D}.
$$

1. If $\tau_F(1 - U) > U\tau_D$, then $E_{\mathrm{mf}}$ is strictly unimodal on $(0, \infty)$: it increases strictly on $(0, f^*)$ and decreases strictly on $(f^*, \infty)$, attaining a unique band-pass maximum at the positive root

    $$
    f^* = \frac{1}{\tau_F}\left(\sqrt{\frac{\tau_F(1 - U)}{U\tau_D}} - 1\right) > 0.
    $$

2. If $\tau_F(1 - U) \le U\tau_D$, then $E_{\mathrm{mf}}'(f) < 0$ for all $f > 0$, so the synapse acts as a low-pass filter on $(0, \infty)$.

**Derivation.** Differentiating $E_{\mathrm{mf}}(f)$ yields

$$
E_{\mathrm{mf}}'(f) = \frac{A U\bigl[\tau_F(1 - U) - U\tau_D - 2 U\tau_D\tau_F f - U\tau_D\tau_F^2 f^2\bigr]}{\bigl(1 + U f(\tau_F + \tau_D) + U f^2\tau_F\tau_D\bigr)^2}.
$$

The quadratic numerator in $f$ has strictly negative leading and linear coefficients ($-U\tau_D\tau_F^2 < 0$ and $-2U\tau_D\tau_F < 0$), so it is strictly decreasing on $[0, \infty)$. Hence it has a unique positive root $f^*$ if and only if its value at $f = 0$, namely $\tau_F(1 - U) - U\tau_D$, is strictly positive; completing the square $U\tau_D(1 + f\tau_F)^2 = \tau_F(1 - U)$ gives the closed form for $f^*$.

## Depends on

- [Steady-state efficacy of a Tsodyks–Markram synapse under periodic spiking](periodic-train-steady-state-depression-facilitation.md)

## Proof depends on

- [Steady-state efficacy of a Tsodyks–Markram synapse under periodic spiking](periodic-train-steady-state-depression-facilitation.md)

## Sources

- M. Tsodyks, K. Pawelzik, and H. Markram, "Neural networks with dynamic synapses," *Neural Computation* 10(4) (1998), 821–835, §2. <https://doi.org/10.1162/089976698300017502>
- P. Dayan and L. F. Abbott, *Theoretical Neuroscience*, MIT Press, 2001, Ch. 5, §5.8. <https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/>
