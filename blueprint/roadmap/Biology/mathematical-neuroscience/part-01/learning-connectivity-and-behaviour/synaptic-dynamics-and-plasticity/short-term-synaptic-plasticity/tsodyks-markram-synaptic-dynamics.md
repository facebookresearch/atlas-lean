# Tsodyks–Markram model of short-term synaptic depression and facilitation

The Tsodyks–Markram phenomenological synapse tracks a depletable fraction of available neurotransmitter resources and a facilitating release utilization variable driven by presynaptic spike times.

**Definition.** Fix baseline release utilization $U \in (0, 1]$, depression recovery time constant $\tau_D > 0$, facilitation decay time constant $\tau_F > 0$, and absolute synaptic efficacy $A > 0$. Given an ordered sequence of presynaptic spike times $0 < t_1 < t_2 < \dots$, the *Tsodyks–Markram synaptic state* $(x(t), u(t)) \in [0, 1] \times [0, 1]$ evolves between spikes according to the linear relaxation ODEs

$$
\frac{dx}{dt} = \frac{1 - x}{\tau_D}, \qquad \frac{du}{dt} = -\frac{u}{\tau_F},
$$

and undergoes instantaneous jumps at each spike time $t_k$ from left limits $(x_k^-, u_k^-)$ to right limits $(x_k^+, u_k^+)$ given by

$$
u_k^+ = u_k^- + U(1 - u_k^-), \qquad x_k^+ = x_k^- - u_k^+ x_k^- = (1 - u_k^+)x_k^-.
$$

The *postsynaptic response amplitude* evoked by the $k$-th spike is $E_k = A\, u_k^+ x_k^-$.

**Invariance and limits.** Starting from the resting initial condition $(x(0), u(0)) = (1, 0)$, the first spike produces $u_1^+ = U$, $x_1^+ = 1 - U$, and response $E_1 = A U$. By induction across every interspike interval and jump, $x(t) \in [0, 1]$ and $u(t) \in [0, 1]$ for all $t \ge 0$. In the purely depressing limit $\tau_F \to 0^+$, $u_k^- = 0$ and $u_k^+ = U$ at every spike.

## Depends on

None.

## Proof depends on

None.

## Informally uses

- [Conductance-based synaptic current and effective membrane time constant](../conductance-based-synapses/synaptic-conductance-current.md)

## Sources

- M. V. Tsodyks and H. Markram, "The neural code between neocortical pyramidal neurons depends on neurotransmitter release probability," *Proceedings of the National Academy of Sciences* 94(2) (1997), 719–723. <https://doi.org/10.1073/pnas.94.2.719>
- M. Tsodyks, K. Pawelzik, and H. Markram, "Neural networks with dynamic synapses," *Neural Computation* 10(4) (1998), 821–835, Eq. (2.2). <https://doi.org/10.1162/089976698300017502>
