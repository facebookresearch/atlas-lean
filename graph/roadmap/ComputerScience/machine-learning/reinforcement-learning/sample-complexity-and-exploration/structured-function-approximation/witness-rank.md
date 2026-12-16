# Witness rank of a measurable-kernel model class

Let $\mathcal{X}$ be a measurable space
of contexts, $\mathcal{A}$ a finite nonempty measurable space of actions, $H \in \mathbb{N}$ a
horizon and $\ell : \mathcal{X} \to \{0, \dots, H\}$ any map, the level of a context. A model
$M$ is an initial probability measure on $\mathcal{X}$ with probability kernels from
$\mathcal{X} \times \mathcal{A}$ giving reward laws $R_{x,a}$ on $\mathbb{R}$ and transition laws
$P_{x,a}$ on $\mathcal{X}$; nothing ties these laws to the levels. Its optimal values after $n$
steps are $V_{M,0} = 0$ and
$V_{M,n+1}(x) = \max_{a} \big( \mathbb{E}_{r \sim R_{x,a}} r +
\mathbb{E}_{x' \sim P_{x,a}} V_{M,n}(x') \big)$, and its optimal action values are
$Q_M(x, a) = 0$ when $\ell(x) = H$ and
$Q_M(x, a) = \mathbb{E}_{r \sim R_{x,a}} r + \mathbb{E}_{x' \sim P_{x,a}} V_{M,H-\ell(x)-1}(x')$
otherwise. Here and below, the expectation of a function that is not integrable is $0$.

Let $M^\star$ be a model, the true model, let $\mathcal{M}$ be a finite set of models, each model
$M$ with a policy $\pi_M : \mathcal{X} \to \mathcal{A}$, any function given as an argument, let
$\mathcal{F}$ be a set of functions
$\mathcal{X} \times \mathcal{A} \times \mathbb{R} \times \mathcal{X} \to \mathbb{R}$, let
$\kappa, \beta \in \mathbb{R}$ and let $h \in \{0, \dots, H - 1\}$ be a step. A mixture
$\int \mu_x \, \nu(dx)$ of a family of measures $x \mapsto \mu_x$ that is not
$\nu$-almost everywhere measurable is the zero measure. For models $M, M' \in \mathcal{M}$, let
$d_0$ be the initial law of $M^\star$ and $d_{n+1} = \int P^\star_{x, \pi_M(x)} \, d_n(dx)$ for
$n \in \mathbb{N}$, the measures of the contexts reached by running $\pi_M$ in $M^\star$; and for
a model $N$ let

$$
J_N = \int \delta_x \otimes \delta_{\pi_{M'}(x)} \otimes R^N_{x, \pi_{M'}(x)} \otimes
P^N_{x, \pi_{M'}(x)} \, d_h(dx),
$$

a measure on $\mathcal{X} \times \mathcal{A} \times \mathbb{R} \times \mathcal{X}$, with the
reward and the next context drawn independently. When $\pi_M$ and $\pi_{M'}$ are measurable,
$d_h$ is the law of the context $x_h$ reached after $h$ steps and $J_N$ is the probability law of
$(x_h, a_h, r, x')$ along this rollout, with $a_h = \pi_{M'}(x_h)$. The witnessed model misfit of
$M'$ is

$$
\mathcal{W}(M, M', h; \mathcal{F}) = \sup_{f \in \mathcal{F}}
\big( \mathbb{E}_{J_{M'}} f - \mathbb{E}_{J_{M^\star}} f \big) \in [-\infty, \infty],
$$

one test function for all contexts, and $-\infty$ for empty $\mathcal{F}$; the average Bellman
error is

$$
\mathcal{E}_B(M, M', h) = \mathbb{E}_{(x, a, r, y) \sim J_{M^\star}}
\big[ Q_{M'}(x, a) - r - Q_{M'}(y, \pi_{M'}(y)) \big].
$$

Let $\mathcal{N}_{\kappa,h}$ be the set of real matrices $B$ with rows and columns indexed by
$\mathcal{M}$ such that $\kappa\, \mathcal{E}_B(M, M', h) \le B(M, M') \le
\mathcal{W}(M, M', h; \mathcal{F})$ for all $M, M' \in \mathcal{M}$. The witness rank is

$$
\mathrm{W}(\kappa, \beta, \mathcal{M}, \mathcal{F}, h) =
\inf_{B \in \mathcal{N}_{\kappa,h}} \operatorname{rank}(B, \beta) \in \mathbb{N} \cup \{\infty\},
$$

where $\operatorname{rank}(B, \beta)$ is the least $k$ with $B = U V^{\mathsf T}$ for real
matrices $U$ and $V$ with $k$ columns whose rows satisfy
$\lVert u_i \rVert_2 \lVert v_j \rVert_2 \le \beta$, and $\infty$ when there is none; the witness
rank is $\infty$ when $\mathcal{N}_{\kappa,h}$ is empty. The rank is bounded, not the ordinary
one.

In Lean the levels are `level : X → Fin (H + 1)`, the step is `h : Fin H`, the policies are
`pol : Model X A → X → A`, and the rank is `Matrix.boundedFactorizationRank`.

## Remarks

The source's claims beyond the statement above. Sun and coauthors describe $\mathcal{W}(M, M', h; \mathcal{F})$ as an integral
probability metric between two laws on $\mathcal{X} \times \mathcal{A} \times \mathcal{R} \times
\mathcal{X}$ with a common marginal on context-action pairs, the law of those pairs when the
optimal policy $\pi_M$ of a candidate model $M$ runs in the true environment, and with the
conditional laws of $(r, x')$ given by $M'$ and by the true model $M^\star$ (Section 4, p. 6). No
source settles this claim for a class $\mathcal{F}$ that is not symmetric. They add that for the
unit ball $\mathcal{F} = \{f : \lVert f \rVert_\infty \le 1\}$ the misfit is the expected
total-variation distance
$\mathbb{E}\big[\lVert R'_{x_h,a_h} \circ P'_{x_h,a_h} - R^\star_{x_h,a_h} \circ
P^\star_{x_h,a_h} \rVert_{TV}\big]$ over $x_h \sim \pi_M$ and $a_h \sim \pi_{M'}$, where
$R_{x,a} \circ P_{x,a}$ draws $r \sim R_{x,a}$ and $x' \sim P_{x,a}$ independently (their
Eq. (3), Section 4, p. 6). The source states this without proof. Their witness rank is defined
after their Assumption 2, which takes $\mathcal{F}$ finite, symmetric and bounded by $2$ in the
sup norm, with $\mathcal{W}(M, M', h; \mathcal{F}) \ge \mathcal{E}_B(Q_M, Q_{M'}, h)$ for all
$M, M' \in \mathcal{M}$ (Section 4, p. 7); they recall that their Assumptions 1 and 2 hold
(Section 5.2, p. 9), and Definition 5 takes $\kappa \in (0, 1]$ (p. 9). In that setting they
remark (Section 5.2, p. 9) that $\beta$ is usually left out of the notation, as their sample
complexity bounds depend on it only logarithmically; that for $A(M, M') = \mathcal{W}(M, M', h)$
the rank counts the context distributions needed to detect a nonzero misfit of every incorrect
model, since at most $\mathrm{rank}(\mathcal{W})$ rows are linearly independent and each nonzero
column has a nonzero entry in one of them; and that for the Bellman error matrix
$A(M, M') = \kappa \mathcal{E}_B(M, M', h)$ the rank, the Bellman rank, bounds the witness rank
from above by construction and is small in many settings, among them tabular and low-rank MDPs
and reactive POMDPs and PSRs, referring to Section 2 of Jiang et al. (2017). No source settles
this claim for a model class without Bellman domination.

## Sources

- W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Definition 3 (Eq. (2)), Eq. (4) and Definition 5, for a contextual decision process whose rewards lie in $[0, 1]$ with total reward at most $1$, a model class that includes the true model (their Assumption 1), $\pi_M$ the optimal policy of $M$, a finite symmetric test class bounded by $2$ with $\mathcal{W} \ge \mathcal{E}_B$ (their Assumption 2), $\kappa \in (0, 1]$ and $h \in [H]$ numbered $h + 1$; Definition 5 writes the infimum as a minimum.
