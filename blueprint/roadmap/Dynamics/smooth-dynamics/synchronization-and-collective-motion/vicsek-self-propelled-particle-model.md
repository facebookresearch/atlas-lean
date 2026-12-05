# Vicsek self-propelled particle model

The **Vicsek model** evolves $N \ge 2$ constant-speed self-propelled particles on a periodic two-dimensional torus $[0, L)^2$ by aligning each particle's heading at discrete step $t + 1$ with the average heading of particles within interaction radius $R > 0$, perturbed by i.i.d. angular noise of amplitude $\eta \in [0, 2\pi]$.

## Definition

Fix integers $N \ge 2$, domain side length $L > 0$, interaction radius $R > 0$, speed $v_0 > 0$, time step $\Delta t > 0$, and noise amplitude $\eta \in [0, 2\pi]$. Each particle $i \in \{1, \dots, N\}$ carries a position $x_i(t) \in \mathbb{T}_L^2 = (\mathbb{R}/L\mathbb{Z})^2$ and a heading angle $\theta_i(t) \in \mathbb{R}/2\pi\mathbb{Z}$. Let $d_L$ denote the torus Euclidean distance on $\mathbb{T}_L^2$, and define the metric neighborhood $B_i(t) = \{j \in \{1, \dots, N\} : d_L(x_i(t), x_j(t)) \le R\}$ (always nonempty since $i \in B_i(t)$).

At each discrete step $t \in \mathbb{Z}_{\ge 0}$, draw independent angular perturbations $\xi_i(t) \sim \mathrm{Unif}[-\eta/2, \eta/2]$ and update

$$
x_i(t + 1) = x_i(t) + v_0 \Delta t\, \bigl(\cos\theta_i(t),\, \sin\theta_i(t)\bigr) \pmod{L},
$$

$$
\theta_i(t + 1) = \operatorname{Arg}\!\left(\sum_{j \in B_i(t)} e^{\mathrm{i}\theta_j(t)}\right) + \xi_i(t) \pmod{2\pi},
$$

with a fixed measurable convention when the resultant sum vanishes (for example, keeping $\theta_i(t)$ before adding $\xi_i(t)$). Collective orientational order is measured by the **polarization order parameter**

$$
v_a(t) = \frac{1}{N} \left|\sum_{j=1}^N e^{\mathrm{i}\theta_j(t)}\right| \in [0, 1],
$$

which equals $1$ at complete alignment and has expectation $O(N^{-1/2})$ in an isotropic disordered state.

## Depends on

None.

## Proof depends on

None.

## Sources

- T. Vicsek, A. Czirók, E. Ben-Jacob, I. Cohen, and O. Shochet, ["Novel type of phase transition in a system of self-driven particles"](https://doi.org/10.1103/PhysRevLett.75.1226), *Physical Review Letters* 75 (1995), no. 6, 1226–1229, Equations (1)–(3).
- H. Chaté, F. Ginelli, G. Grégoire, and F. Raynaud, ["Collective motion of self-propelled particles interacting without cohesion"](https://doi.org/10.1103/PhysRevE.77.046113), *Physical Review E* 77 (2008), 046113, Section II.
