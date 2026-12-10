# Exit from rXD only to RXD via time bounds

This page concerns the piecewise-affine (PWA) reduction of a circadian clock with a sequestration repression motif. It asks into which region a trajectory can pass next after it enters region rXD from region rXd.

**Model.** The skeleton clock model has activator CLOCK:BMAL1, DBP, REV-ERB and repressor PER:CRY. After nondimensionalization, $b$, $d$, $r$ and $p$ are the rescaled concentrations of CLOCK:BMAL1, DBP, REV-ERB and PER:CRY, and the difference $x=b-p$ of activator and repressor governs the dynamics. In the limit of infinitely fast sequestration the two species cannot coexist, so the free activator is $f_b(x)=\max\{x,0\}$. Replacing the decreasing Hill function of $r$ by a switch gives the piecewise-affine (PWA) system

$$\dot x=h_s(r)-\epsilon d,\qquad \dot d=f_b(x)-\beta d,\qquad \dot r=\gamma d-\delta r,\qquad h_s(r)=\mathbf 1\{r<1\},$$

with $\beta,\gamma,\delta,\epsilon>0$, where $\mathbf 1\{r<1\}$ is $1$ if $r<1$ and $0$ otherwise. Its threshold surfaces $r=1$, $x=0$ and $d=d^*=\delta/\gamma$ cut the state space into regions labeled R/r ($r>1$ or $r<1$), X/x ($x>0$ or $x<0$) and D/d ($d>d^*$ or $d<d^*$), and each region carries a linear time-invariant subsystem. A stage is the time a trajectory spends in one region, and it has the name of that region.

**Bounds.** Let $H=1-\epsilon d^*$. The number $\underline x=H\sqrt{d^*}$ is a lower bound for $x$ at the transition rXd$\to$rXD, $\overline x=\big(\sqrt{\beta^2d^{*2}+2Hd^*}-\beta d^*\big)/H$ is an upper bound, and $G=\overline x-\beta d^*$.

**Theorem.** If stage rXD is entered from rXd and
$$\sqrt{\frac{2}{\gamma(\underline x-\beta/\epsilon)}}<\frac{\sqrt{G^2+2H^2/\epsilon}-G}{H},$$
then the only possible exit is to RXD.

The left side bounds from above the time for $r$ to reach $1$, and the right side bounds from below the time for $d$ to reach $1/\epsilon$, which must happen before $x$ or $d$ can cross its threshold.

## Expansion

Each region's subsystem is linear, so trajectories are explicit and the times and values at region crossings can be bounded (Lemmas 7.1–7.2 bound $x$ after stage rXd).

## Sources

- B. Böbel, M. Chaves, J.-L. Gouzé, "Circadian Clock Model with Sequestration Repression Motif: Existence of Periodic Orbits and Entrainment Properties", *Interface Focus* 15(3) (2025), 20250008, Section 3.1, Theorem 3.5, <https://doi.org/10.1098/rsfs.2025.0008> (preprint arXiv:2506.03649).
