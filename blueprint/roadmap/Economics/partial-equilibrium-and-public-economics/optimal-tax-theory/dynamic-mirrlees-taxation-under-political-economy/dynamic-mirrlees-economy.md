# The dynamic Mirrlees economy

A continuum $I$ of individuals of measure one lives in discrete time $t = 0, 1, 2, \dots$. Individual $i$ has period
utility $u(c^i_t, l^i_t \mid \theta^i_t)$ of consumption $c^i_t \ge 0$ and labour $l^i_t \in [0, \bar l]$, where the type
$\theta^i_t$ lies in a finite ordered set $\Theta = \{\theta_0, \theta_1, \dots, \theta_N\}$ of reals ($\theta_j$ is a higher skill
than $\theta_{j-1}$, and $\theta_0$ is the worst type). Each individual's lifetime type sequence $\theta^{i,\infty} \in \Theta^\infty$ is
drawn independently from the same measure $\mu^\infty$, so there is no aggregate uncertainty; $G^t$ is the distribution of
histories $\theta^t \in \Theta^t$ across individuals. Individual $i$ knows only the history $\theta^{i,t}$ at time $t$, which no one
else observes, and maximizes

$$\mathbb{E}\big[\sum_{s=0}^\infty \beta^s u(c^i_{t+s}, l^i_{t+s} \mid \theta^i_{t+s}) \mid \theta^{i,t}\big]$$

with a common discount factor $\beta \in (0, 1)$.

*Assumption 1 (utility)*: for every $\theta \in \Theta$,

$$u(\cdot, \cdot \mid \theta) : \mathbb{R}_+ \times [0, \bar l] \to \mathbb{R}$$

is twice
continuously differentiable, jointly concave, non-decreasing in $c$ and non-increasing in $l$, and the single-crossing condition
holds: $u_c(c, l \mid \theta)/|u_l(c, l \mid \theta)|$ is increasing in $\theta$ for all $c$ and $l$.

Output is $Y = F(K, L)$ from capital $K$ and aggregate labour $L$, starting from $K_0 > 0$.

*Assumption 2 (production)*: $F$ is strictly increasing and continuously differentiable in $K$ and $L$, has constant returns to scale,
satisfies $\lim_{L \to 0} F_L(K, L) = \infty$ for all $K > 0$ and $\lim_{K \to \infty} F_K(K, L) < 1$ for all $L \in [0, \bar l]$, and
$F(K, 0) = 0$; capital depreciates fully after use.

## Depends on

None: the definitions on this page use no other page.

## Proof depends on

None: a definition has no proof.

## Sources

- Daron Acemoglu, Mikhail Golosov and Aleh Tsyvinski, "Dynamic Mirrlees Taxation under Political Economy Constraints", *The Review of Economic Studies* 77(3) (volume dated 2010; first published online December 2009), 841–881, <https://doi.org/10.1111/j.1467-937X.2009.00587.x>, Section 2.1 (the environment, Assumptions 1 and 2).
