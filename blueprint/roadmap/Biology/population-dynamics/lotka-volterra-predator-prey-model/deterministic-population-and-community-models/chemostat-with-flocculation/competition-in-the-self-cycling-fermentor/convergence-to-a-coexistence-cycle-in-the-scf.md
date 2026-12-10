# Convergence to a coexistence cycle in the SCF

This page is about two microbial species without decay that compete for one limiting nutrient in a nutrient-driven self-cycling fermentor (SCF). It asks what form the long-term coexistence of the two species takes when each species can invade the single-species cycle of the other.

**Model.** In a self-cycling fermentor, two microbial populations $x_1, x_2$ consume one limiting nutrient $s$. Between decanting events,

$$\dot s = -\sum_{j=1}^2 x_j f_j(s), \qquad \dot x_j = x_j\bigl(f_j(s) - d_j\bigr), \qquad s(t) \ne \bar s,$$

and whenever the nutrient falls to the trigger level $\bar s$ a fraction $r \in (0,1)$ of the medium is replaced by fresh medium at concentration $s^{\mathrm{in}} > \bar s > 0$:

$$s(t^+) = r s^{\mathrm{in}} + (1-r)\, s(t^-), \qquad x_j(t^+) = (1-r)\, x_j(t^-), \qquad s(t^-) = \bar s.$$

Here $z(t^-)$ and $z(t^+)$ are the left and right limits of a quantity $z$ at time $t$. Yields are scaled to $1$. The $d_j \ge 0$ are decay rates. Each $f_j$ is $C^1$, non-decreasing, with $f_j(0) = 0$. Let $\bar s^+ = r s^{\mathrm{in}} + (1-r)\bar s$.

**Single-species orbits and multipliers.** The species-$j$ orbit is the unique nontrivial periodic orbit with only species $j$ present ([Global stability of the SCF single-species cycle](global-stability-of-the-scf-single-species-cycle.md)). Its Floquet multipliers are the eigenvalues of the linearization, about that orbit, of the one-period map of the impulsive system (impulsive Floquet theory). Each single-species orbit has Floquet multipliers $1$, $1-r$ and a third one $\Lambda_{jk}$ (orbit of species $j$, invader $k$).

**Theorem.** Let $n = 2$ and $d_1 = d_2 = 0$, and start from $s(0) = \bar s^+$; when both $|\Lambda_{jk}| > 1$, all solutions with both species present converge to a positive periodic orbit with one impulse per period.

## Proof sketch

Solutions approach the invariant set where $s + x_1 + x_2 = s^{\mathrm{in}}$ ([Mass conservation in the SCF without decay](mass-conservation-in-the-scf-without-decay.md)). On that set, [Trichotomy for two-species SCF without decay](trichotomy-for-two-species-scf-without-decay.md) lists the possible outcomes. When both $|\Lambda_{jk}| > 1$, both boundary orbits are unstable and both species persist ([Mutual invasibility gives persistence in the SCF](mutual-invasibility-gives-persistence-in-the-scf.md)), so only the periodic orbit with both species present remains.

## Sources

- Stacey R. Smith, Tyler Meadows and Gail S.K. Wolkowicz, "Competition in the nutrient-driven self-cycling fermentation process", *Nonlinear Analysis: Hybrid Systems* 54 (2024), 101519, <https://doi.org/10.1016/j.nahs.2024.101519>. Preprint version: arXiv:2405.08735 (2024), Corollary 1, <https://doi.org/10.48550/arXiv.2405.08735>.
