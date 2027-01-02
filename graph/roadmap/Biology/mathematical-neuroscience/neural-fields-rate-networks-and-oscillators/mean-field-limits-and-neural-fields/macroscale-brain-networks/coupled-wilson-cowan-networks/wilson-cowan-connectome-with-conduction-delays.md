# Wilson–Cowan connectome with conduction delays

Take the refractory-free case $r_E = r_I = 0$ of the
[coupled Wilson–Cowan connectome model](coupled-wilson-cowan-connectome-model.md) with $N \ge 1$ regions, and
give each ordered pair $(k, j)$ of regions a conduction delay $\tau_{kj} > 0$, for instance
$\tau_{kj} = d_{kj}/v$ for a path of length $d_{kj} > 0$ from region $j$ to region $k$ and a conduction
speed $v > 0$. The **delayed connectome** is the system of delay differential equations, for
$k = 1, \dots, N$,

$$
\tau_E \frac{dE_k}{dt}(t) = -E_k(t) + S_E\Bigl(c_{EE} E_k(t) - c_{EI} I_k(t) + \kappa \sum_{j=1}^N C_{kj} E_j(t - \tau_{kj}) + P_k\Bigr),
$$

$$
\tau_I \frac{dI_k}{dt}(t) = -I_k(t) + S_I\bigl(c_{IE} E_k(t) - c_{II} I_k(t) + Q_k\bigr).
$$

Put $\tau_{\max} = \max_{k,j} \tau_{kj}$. A solution with history
$\varphi \in C([-\tau_{\max}, 0], \mathbb{R}^{2N})$ is a continuous function
$(E, I) \colon [-\tau_{\max}, \infty) \to \mathbb{R}^{2N}$ that equals $\varphi$ on $[-\tau_{\max}, 0]$ and
satisfies the equations for $t \ge 0$, with the right derivative at $t = 0$. Only the excitatory
coupling between regions is delayed.

## Expansion

A good expansion:

- finds the locators in Deco et al. (2009) and Cabral et al. (2011) of the network equations and of the simulations
  mentioned under Remarks;
- checks the placement of the delays and the coupling term against the equations of Deco et al., which are in the supplement of
  the article.

## Depends on

- [Coupled macroscale Wilson–Cowan connectome network model](coupled-wilson-cowan-connectome-model.md)
- [Solution of a delay differential equation with discrete delays](../../../../../../Analysis/ordinary-differential-equations/delay-differential-equations/is-delay-solution.md)

## Remarks

The source's claims beyond the statement above.

- Simulations of a network of delay-coupled Wilson–Cowan regions with noise, just below the onset of oscillation, show
  resting-state functional clusters (Deco et al., 2009) (not read; unverified). For the same question Cabral et al. (2011) use
  regions that oscillate on their own, described by Kuramoto phase oscillators, and not this rate model (not read; unverified).

## Sources

- G. Deco, V. Jirsa, A. R. McIntosh, O. Sporns, and R. Kötter, "Key role of coupling, delay, and noise in resting brain fluctuations," *Proceedings of the National Academy of Sciences* 106(25) (2009), 10302–10307. <https://doi.org/10.1073/pnas.0901831106> (not read; unverified). The form of the equations given here is defined here.
- J. Cabral, E. Hugues, O. Sporns, and G. Deco, "Role of local network oscillations in resting-state functional connectivity," *NeuroImage* 57(1) (2011), 130–139. <https://doi.org/10.1016/j.neuroimage.2011.04.010> (not read; unverified)
