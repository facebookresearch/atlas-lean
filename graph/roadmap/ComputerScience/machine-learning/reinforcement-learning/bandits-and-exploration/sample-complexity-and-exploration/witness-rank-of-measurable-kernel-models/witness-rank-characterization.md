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
singletons), and an arbitrary level map `level : X → Fin (H + 1)`; each `Model` supplies an initial
probability law and measurable reward and transition probability kernels, and `pol` assigns an
arbitrary deterministic policy `X → A` to each model. Average Bellman errors and witnessed misfits
are defined directly by the measure and integral expressions built from those kernels and policies,
without requiring contextual-decision-process level/reward axioms or policy optimality. Extended-real misfits retain an unbounded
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

In the source, the models are layered processes with initial law on layer zero, bounded rewards, and model-optimal policies (the measurability conditions on levels and policies are part of this project's kernel encoding); the characterization for arbitrary `level`, `pol`, and `Model` kernels (with arbitrary real $\beta$) is derived here.
