# Hosono–Ilyas traveling waves for a simple diffusive epidemic model

For the diffusive epidemic system $S_t=d_SS_{xx}-\beta SI$, $I_t=d_II_{xx}+\beta SI-\gamma I$, travelling waves invading a disease-free state $(S_0,0)$ exist exactly when $\beta S_0>\gamma$ and the speed is at least $c^*=2\sqrt{d_I(\beta S_0-\gamma)}$.

Let $d_S\ge 0$, $d_I,\beta,\gamma,S_0>0$ and consider travelling waves $(S,I)(x,t)=(\Sigma,\Phi)(x+ct)$ with $c>0$ of $S_t=d_SS_{xx}-\beta SI$, $I_t=d_II_{xx}+\beta SI-\gamma I$ on $\mathbb{R}$, with $\Phi>0$, $\Sigma(-\infty)=S_0$, $\Phi(\pm\infty)=0$ and $\Sigma(+\infty)\in[0,S_0)$.

**Theorem (Hosono and Ilyas, 1995).** Under the hypotheses above, such a travelling wave exists if and only if $\beta S_0>\gamma$ and

$$
c\ge c^*=2\sqrt{d_I\,(\beta S_0-\gamma)} .
$$

The necessity of $c\ge c^*$ comes from the linearization of the infected equation at the disease-free state, whose characteristic roots must be real for a positive profile; existence for $c\ge c^*$ is proved by a shooting argument.

## Depends on

None.

## Proof depends on

- [Asymptotic speed of propagation for the spatial Kermack–McKendrick epidemic](../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/asymptotic-speed-of-propagation-for-the-spatial-kendall-type-epidemic.md)
- [Traveling front of the Fisher–KPP equation](../../../../Analysis/ordinary-differential-equations/is-front.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Diffusive epidemic system and the travelling-wave ODE.
2. Linearization at the disease-free state and the minimal speed $c^*$.
3. Existence by shooting for $c\ge c^*$ and nonexistence for $c<c^*$ or $\beta S_0\le\gamma$.

## Sources

- [Y. Hosono and B. Ilyas, *TRAVELING WAVES FOR A SIMPLE DIFFUSIVE EPIDEMIC MODEL*, Mathematical Models and Methods in Applied Sciences 5 (1995), 935-966](https://doi.org/10.1142/S0218202595000504)
