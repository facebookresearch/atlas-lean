# Group-affine dynamical systems on matrix Lie groups

A continuous-time dynamical system $\dot\chi_t = f_{u_t}(\chi_t)$ on a matrix Lie group $G$ (such as $\mathrm{SO}(3)$, $\mathrm{SE}(3)$, or the extended pose group $\mathrm{SE}_k(3)$ of attitude, velocity, and positions) is group-affine when $f_u(\chi_1\chi_2)$ decomposes affinely in $f_u(\chi_1), f_u(\chi_2), f_u(I)$ for all $\chi_1, \chi_2 \in G$.

Let $G \subseteq \mathrm{GL}_N(\mathbb{R})$ be a matrix Lie group with identity $I$ and Lie algebra $\mathfrak{g} \subseteq \mathbb{R}^{N \times N}$, and let $\mathcal{L}_\xi : \mathbb{R}^d \to \mathfrak{g}$ denote a linear isomorphism mapping $\xi \in \mathbb{R}^d$ to $\xi^\wedge \in \mathfrak{g}$ with matrix exponential $\exp_G(\xi^\wedge) \in G$. Consider a control-driven system $\frac{d}{dt}\chi_t = f_{u_t}(\chi_t)$ on $G$.

1. **Group-affine property.** The vector field $f_u$ is **group-affine** if for every input $u$ and all $\chi_1, \chi_2 \in G$,

    $$
    f_u(\chi_1 \chi_2) = f_u(\chi_1)\chi_2 + \chi_1 f_u(\chi_2) - \chi_1 f_u(I)\chi_2.
    $$

    Examples include rigid-body kinematics on $\mathrm{SE}(3)$ and inertial-navigation / SLAM kinematics on the extended pose group $\mathrm{SE}_k(3)$ (coupling $R \in \mathrm{SO}(3)$, velocity $v \in \mathbb{R}^3$, position $p \in \mathbb{R}^3$, and static landmarks $p_1, \dots, p_{k-2} \in \mathbb{R}^3$).

2. **Left- and right-invariant estimation errors.** Between a true trajectory $\chi_t \in G$ and an estimated trajectory $\hat\chi_t \in G$, the **left-invariant error** $\eta_t^L \in G$ and **right-invariant error** $\eta_t^R \in G$ are defined by

    $$
    \eta_t^L = \chi_t^{-1} \hat\chi_t, \qquad \eta_t^R = \hat\chi_t \chi_t^{-1},
    $$

    which are invariant under left (respectively right) multiplication of both $\chi_t$ and $\hat\chi_t$ by any constant group element $\Gamma \in G$.

## Expansion

Statement prerequisites:

- [Homogeneous transformation matrices represent rigid motions](../robot-kinematics/homogeneous-transformation-matrices-represent-rigid-motions.md)
- [Lie group](../../../Geometry/differential-topology/lie-group.md)

Proof prerequisites:

- [Homogeneous transformation matrices represent rigid motions](../robot-kinematics/homogeneous-transformation-matrices-represent-rigid-motions.md)
- [Lie group](../../../Geometry/differential-topology/lie-group.md)

## Sources

- A. Barrau and S. Bonnabel, *The Invariant Extended Kalman Filter as a Stable Observer*, IEEE Transactions on Automatic Control 62(4) (2017), 1797–1812, [doi:10.1109/TAC.2016.2594085](https://doi.org/10.1109/TAC.2016.2594085), group-affine systems and left/right invariant estimation errors.
