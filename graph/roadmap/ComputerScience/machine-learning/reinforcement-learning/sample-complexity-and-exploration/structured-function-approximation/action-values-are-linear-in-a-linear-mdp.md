# Action values are linear in a linear MDP

In a linear MDP every policy has linear action-value functions: $Q^\pi_h(x,a) = \langle \phi(x,a), w^\pi_h \rangle$ with $w^\pi_h = \theta_h + \int V^\pi_{h+1}\, d\mu_h$. Under the integrated normalization of $\mu_h$ the weights also satisfy $\lVert w^\pi_h \rVert_2 \le 2H\sqrt d$.

**Statement.** Let $(\mathcal{S}, \mathcal{A}, H, \mathbb{P}, r)$ be a [linear MDP](linear-mdp.md) with feature map $\phi$, measures $\mu_h$ and reward vectors $\theta_h$, and rewards in $[0,1]$. Let $\pi = (\pi(\cdot, h))_{h \in [H]}$ be a measurable policy mapping states and steps to actions, with values

$$
V^\pi_h(x) = \mathbb{E}\Big[\sum_{h'=h}^{H} r_{h'}(x_{h'}, \pi(x_{h'}, h')) \,\Big|\, x_h = x\Big], \qquad Q^\pi_h = r_h + \mathbb{P}_h V^\pi_{h+1}, \qquad V^\pi_{H+1} \equiv 0 .
$$

1. (Linearity.) For every $h \in [H]$ the vector

$$
w^\pi_h = \theta_h + \int_{\mathcal{S}} V^\pi_{h+1}(x')\, d\mu_h(x') \in \mathbb{R}^d
$$

satisfies $Q^\pi_h(x,a) = \langle \phi(x,a), w^\pi_h \rangle$ for all $(x,a)$.

2. (Weight bound.) If in addition $\lVert \theta_h \rVert_2 \le \sqrt d$ and the integrated normalization $\lVert \int g\, d\mu_h \rVert_2 \le \sqrt d$ holds for every measurable $g : \mathcal{S} \to [0,1]$, then $\lVert w^\pi_h \rVert_2 \le 2H\sqrt d$ for every $h$.

The first part concerns the action-value functions of every policy, so it uses the linearity of the transition kernel, not only of one value function. Jin et al. state the weight bound (their Lemma B.1) under the total-mass normalization $\lVert \mu_h(\mathcal{S}) \rVert_2 \le \sqrt d$. Its proof uses the integrated form, as Agarwal, Kakade, Krishnamurthy and Sun record, and part 2 is stated under that form.

## Remarks

The source leaves implicit that the policy is measurable, which its values, expectations of sums of rewards, presuppose (Section 2: a policy is a function $\pi : \mathcal{S} \times [H] \to \mathcal{A}$); without it the first part fails, see the Expansion.

## Depends on

- [Linear MDP](linear-mdp.md)

## Proof depends on


- [Finite-horizon policy Bellman equation](finite-horizon-policy-bellman-equation.md)
- [Bounded linear transition backup](bounded-linear-transition-backup.md)

## Expansion

The [finite-horizon policy Bellman equation](finite-horizon-policy-bellman-equation.md) splits the action value into the immediate reward and the expectation of $V^\pi_{h+1}$ under $\mathbb P_h(\cdot\mid x,a)$. For fixed $(x,a)$, integrating against the transition measure amounts to summing the coordinate integrals against $\mu_h$ with coefficients $\phi(x,a)$. This step does not require the integrated normalization. Adding the linear reward gives the stated coefficient vector $w_h^\pi$.

The continuation value is measurable, and $0\le V^\pi_{h+1}\le H$ because there are at most $H$ rewards, each in $[0,1]$. The [bounded linear transition backup](bounded-linear-transition-backup.md) applies the integrated normalization to $V^\pi_{h+1}/H$, giving $\lVert\int V^\pi_{h+1}\,d\mu_h\rVert_2\le H\sqrt d$. Adding the reward vector by the triangle inequality gives $\lVert w_h^\pi\rVert_2\le (1+H)\sqrt d\le 2H\sqrt d$.

Derived here, not stated in the source. To see why policy measurability matters, take the Borel state space $\mathbb R$, two actions $a,b$, and horizon $H=2$. Let $e_1,e_2$ be the standard basis of $\mathbb R^2$. Set $\phi(x,a)=e_1$ for every $x$, $\phi(x,b)=e_2$ for $x\ne 2$, and $\phi(2,b)=(e_1+e_2)/2$. Use reward vectors $\theta_1=0$ and $\theta_2=e_1$. At each stage use the transition kernel $\phi_1(x,u)\delta_0+\phi_2(x,u)U$, where $u\in\{a,b\}$, $\delta_0$ is the point mass at zero, and $U$ is the uniform probability measure on $[0,1]$. Choose a non-Lebesgue-measurable set $N\subseteq[0,1)$ containing $0$, and at stage 2 take action $a$ exactly on $N$. On $[0,1]$, which carries all the transition mass, the stage-2 value $V^\pi_2$ is $\mathbf 1_N$. Its continuation integral is undefined whenever the uniform component has positive weight, even after completing the transition measure. Using the completed measures and assigning zero to an undefined integral, the first-stage action values at features $e_1$, $e_2$, and $(e_1+e_2)/2$ are respectively $1$, $0$, and $0$: the point-mass case gives $1$ since $0\in N$. A linear functional taking the first two values would take $1/2$ at the midpoint.

## Sources

- C. Jin, Z. Yang, Z. Wang and M. I. Jordan, "Provably Efficient Reinforcement Learning with Linear Function Approximation", Conference on Learning Theory (COLT 2020), PMLR 125; journal version Mathematics of Operations Research 48(3):1496–1521, 2023, doi:10.1287/moor.2022.1309. Numbers from arXiv:1907.05388v2: Proposition 2.3 (proof in Appendix A) and Lemma B.1 with its proof. <https://arxiv.org/abs/1907.05388v2>
- A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, "FLAMBE: Structural Complexity and Representation Learning of Low Rank MDPs", Advances in Neural Information Processing Systems 33 (NeurIPS 2020). Numbers from arXiv:2006.10814v2: Definition 1 and its footnote, which attributes the integrated normalization to the proof of Jin et al.'s Lemma B.1. <https://arxiv.org/abs/2006.10814v2>
