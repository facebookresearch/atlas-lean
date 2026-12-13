# Carpenter's geometric singular perturbation existence theorem for Hodgkin–Huxley impulses

This node covers G. A. Carpenter's topological existence theorem (1977) for traveling homoclinic action-potential pulses and periodic wave trains of nerve-conduction equations of Hodgkin–Huxley type. Passing to the traveling-wave coordinate $\xi = x + c t$ converts the four-dimensional Hodgkin–Huxley reaction–diffusion PDE into a five-dimensional ODE in $(V, W = V', m, h, n)$; Carpenter treats it as a slow–fast system with fast variables $(V, W, m)$ and slow inactivation/recovery variables $(h, n)$, whose rates are scaled by a small parameter $\varepsilon > 0$. Using Conley's isolating blocks and Wazewski's topological shooting principle across singular jump segments connecting the resting and excited slow manifolds, Carpenter proved that, under her hypotheses on the fast and slow subsystems, for all sufficiently small $\varepsilon > 0$ there exist wave speeds $c > 0$ admitting:

1. A homoclinic traveling action-potential pulse asymptotic to the resting state as $\xi \to \pm\infty$.
2. Families of finite-burst multi-pulse homoclinic solutions and periodic traveling wave trains.

The physiological Hodgkin–Huxley equations contain no small parameter, so the theorem concerns this singularly perturbed family. For the FitzHugh–Nagumo equations the corresponding existence result for small $\varepsilon$ was proved by S. P. Hastings (1976) with a shooting argument, and by Carpenter's method; that case is planned in Expansion item 3 of [Existence of travelling pulses for the FitzHugh–Nagumo equations](../../fitzhugh-nagumo-model/travelling-pulses-in-nerve-models/existence-of-travelling-pulse-solutions-of-the-fitzhugh-nagumo-equatio.md).

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Traveling-wave reduction of the Hodgkin–Huxley cable PDE to the 5D slow–fast ODE system in $(V, W, m, h, n)$ and identification of its fast/slow singular manifolds.
2. Construction of the singular homoclinic orbit (fast depolarization front, excited slow branch, fast repolarization back, resting slow branch).
3. Isolating-block / Conley-index shooting proof establishing persistence of the true homoclinic traveling pulse and periodic wave trains for small $\varepsilon > 0$ under Carpenter's hypotheses (Carpenter, 1977), with the FitzHugh–Nagumo case left to the [FitzHugh–Nagumo pulse page](../../fitzhugh-nagumo-model/travelling-pulses-in-nerve-models/existence-of-travelling-pulse-solutions-of-the-fitzhugh-nagumo-equatio.md).

## Sources

- G. A. Carpenter, "A geometric approach to singular perturbation problems with applications to nerve impulse equations", *Journal of Differential Equations* 23 (1977), 335–367.
- S. P. Hastings, "On the existence of homoclinic and periodic orbits for the FitzHugh–Nagumo equations", *Quarterly Journal of Mathematics* 27 (1976), 123–134.
