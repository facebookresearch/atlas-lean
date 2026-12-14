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
$\kappa, \beta \in \mathbb{R}$ and let $h \in \{0, \dots, H - 1\}$ be a step. For models
$M, M' \in \mathcal{M}$ and a model $N$, let $J_N$ be the law of $(x_h, a_h, r, x')$ when $x_h$ is
the context reached by running $\pi_M$ for $h$ steps in $M^\star$ from its initial law,
$a_h = \pi_{M'}(x_h)$, and $r \sim R^N_{x_h, a_h}$ and $x' \sim P^N_{x_h, a_h}$ are drawn
independently; these laws are those of a rollout when the policies are measurable. The witnessed
model misfit of $M'$ is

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
one: the $1 \times 1$ matrix $[2]$ has ordinary rank $1$ but $\operatorname{rank}([2], 1) = \infty$.

In Lean the levels are `level : X → Fin (H + 1)`, the step is `h : Fin H`, the policies are
`pol : Model X A → X → A`, and the rank is `Matrix.boundedFactorizationRank`.

## Remarks

The source's claims beyond the statement above. Sun and coauthors write: "$\mathcal{W}(M, M', h; \mathcal{F})$ is the IPM between
two distributions over $\mathcal{X} \times \mathcal{A} \times \mathcal{R} \times \mathcal{X}$ with
the same marginal over $\mathcal{X} \times \mathcal{A}$ but two different conditionals over
$(r, x')$, according to $M'$ and the true model $M^\star$, respectively. The marginal over
$\mathcal{X} \times \mathcal{A}$ is the distribution over context-action pairs when $\pi_M$, the
optimal policy of another candidate model $M$, is executed in the true environment." (Section 4,
p. 6). They continue: "When $\mathcal{F} = \{f : \lVert f \rVert_\infty \le 1\}$, the witnessed
model misfit becomes $\mathcal{W}(M, M', h; \mathcal{F}) = \mathbb{E}\big[\lVert R'_{x_h,a_h} \circ
P'_{x_h,a_h} - R^\star_{x_h,a_h} \circ P^\star_{x_h,a_h} \rVert_{TV} \mid x_h \sim \pi_M,
a_h \sim \pi_{M'}\big]$, (3) where $R_{x,a} \circ P_{x,a}$ is the distribution over
$\mathcal{R} \times \mathcal{X}$ with $r \sim R_{x,a}$, $x' \sim P_{x,a}$ independently."
(Section 4, p. 6). The source states this without proof. Of the witness rank they write: "We
typically suppress the dependence on $\beta$ because it appears only logarithmically in our
sample complexity bounds." (Section 5.2, p. 9), "To build intuition for the definition, first
consider the extreme where $A(M, M') = \mathcal{W}(M, M', h)$. The rank of this matrix
corresponds to the number of context distributions required to verify non-zero witnessed model
misfit for all incorrect models. This follows from the fact that there are at most
$\mathrm{rank}(\mathcal{W})$ linearly independent rows (context distributions), so any non-zero
column (an incorrect model) must have a non-zero in at least one of these rows." (Section 5.2,
p. 9) and "At the other extreme, we have $A(M, M') = \kappa \mathcal{E}_B(M, M', h)$, the Bellman
error matrix. The rank of this matrix, called Bellman rank, provides an upper bound on the
witness rank by construction, and is known to be small for many natural RL settings, including
tabular and low-rank MDPs, reactive POMDPs, and reactive PSRs (see Section 2 of Jiang et al.
(2017) for details)." (Section 5.2, p. 9). The source states this without proof.

## Sources

- W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Definition 3 (Eq. (2)), Eq. (4) and Definition 5, for a contextual decision process whose rewards lie in $[0, 1]$ with total reward at most $1$, with $\pi_M$ the optimal policy of $M$, $\kappa \in (0, 1]$ and $h \in [H]$ numbered $h + 1$; Definition 5 writes the infimum as a minimum.
