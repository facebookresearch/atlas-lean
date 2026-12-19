# Bounded-factorization characterization of the measurable-kernel witness rank

For a finite
model class on a general measurable context space, the stagewise rank is the least nonnegative
`β`-bounded-factorization dimension of a matrix between scaled average Bellman errors and witnessed
model misfits. Dimension zero is allowed, and the rank is infinite exactly when no admissible
bounded factorization exists. These characterizations hold for an arbitrary test class, assuming a horizon $H > 0$, a scale $0 < \kappa \le 1$, and any real bound $\beta$; the horizon supremum is
attained at some stage. Bellman domination is needed only for the conditional claim that the
real-projected misfit matrix is admissible and that some admissible matrix attains the minimum,
including an infinite minimum.

Models share the measurable context space, the finite nonempty action space (with measurable
singletons) and the level map; their initial distributions may differ. Reward and transition kernels
are measurable probability kernels. The true model and every model in the class are measurable
contextual decision processes: levels are measurable, initial mass sits on level zero, transitions
from levels below the horizon `H` land on the next level, rewards lie in $[0, 1]$ almost surely, and
total reward is at most one almost surely under every measurable deterministic policy. Selected
policies are measurable and optimal at every context
in their own models. Optimal values are computed by finite-horizon dynamic programming,
independently of initial laws. Misfit chooses one test before averaging, uses true visitation,
and draws rewards and next contexts independently. Extended-real misfits retain an unbounded
supremum for arbitrary test classes (the empty class gives $\bot$, so not an integral probability
metric in general). Lean stage `h` is source stage $h + 1$, and terminal action values vanish
at level `H`.

The source's Definition 5 defines the witness rank at stage $h$ as the minimum of
$\operatorname{rank}(A, \beta)$ over the set $\mathcal{N}_{\kappa,h}$ of real square matrices $A$,
indexed by the model class, that lie entrywise between $\kappa$ times the average Bellman errors and
the witnessed model misfits; $\operatorname{rank}(A, \beta)$ is the smallest integer $k$ such that
$A = UV^\top$ with $k$-column matrices $U$ and $V$ whose rows satisfy
$\|u_i\|_2 \|v_j\|_2 \le \beta$. This theorem states that rank in extended-natural form, as the
$\mathbb{N}_\infty$ infimum of `Matrix.boundedFactorizationRank` over the admissible matrices, and
its attainment claim says the infimum is a minimum. The characterization for an arbitrary test
class, the explicit infinite-rank case and the absence of a realizability assumption are features of
this theorem, not of Definition 5.

## Sources

- W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free Approaches*, COLT 2019, PMLR 99:2898–2933; https://arxiv.org/abs/1811.08540v3, Sections 2.1–2.2, Definition 3, Eqs. (2)–(4), Assumption 2 and Definition 5.

The source assumes the models are contextual decision processes, each selected policy is optimal for its model, and $\beta > 0$; the characterization without those four assumptions is derived here.
