# The safe backward image of a backup-invariant set is invariant under the backup law

Let
$X$ be a set of states and $U$ a set of inputs, let $F : X \times U \to X$ be the step map of the
discrete-time system $x(k+1) = F(x(k), u(k))$, and let $u_b : X \to U$ be a backup control law.
Write $\phi(i; x)$ for the state reached after $i$ steps under $u_b$ from $x$: $\phi(0; x) = x$
and $\phi(i + 1; x) = F(\phi(i; x), u_b(\phi(i; x)))$. Let $C_A \subseteq X$ be a constraint set
and $C_b \subseteq C_A$ a backup set invariant under the backup law: $\phi(1; x) \in C_b$ for
every $x \in C_b$. For a horizon $N \ge 1$ let

$$C_S = \{x \in X : \phi(i; x) \in C_A \text{ for } i = 0, \dots, N - 1, \text{ and }
\phi(N; x) \in C_b\}.$$

Then:

1. $C_b \subseteq C_S \subseteq C_A$;
2. $C_S$ is invariant under the backup law: $\phi(1; x) \in C_S$ for every $x \in C_S$;
3. the simulation-based simplex filter keeps every closed-loop trajectory that starts in $C_S$
   inside $C_S$ and inside $C_A$. At each time $k$ the filter applies the desired input $u(k)$
   when $F(x(k), u(k)) \in C_S$, and applies $u_b(x(k))$ otherwise. The desired inputs
   $u(0), u(1), \dots$ are arbitrary.

The proof does not use $N \ge 1$: for $N = 0$ the set $C_S$ is $C_b$.

## Sources

- derived here, for the safe backward image (26) and the simulation-based simplex filter, Algorithm 2, of K. L. Hobbs, M. L. Mote, M. C. L. Abate, S. D. Coogan and E. M. Feron, "Run Time Assurance for Safety-Critical Systems: An Introduction to Safety Filtering Approaches for Complex Control Systems", arXiv:2110.03506v2, https://arxiv.org/abs/2110.03506v2, section "Canonical Algorithms", pp. 32–35, which are stated there for the deterministic discrete-time system (25) with states in a set $X \subseteq \mathbb R^n$ and inputs in a set $U \subset \mathbb R^m$. That section states that $C_S$ is forward invariant under $u_b$, and that the filter keeps the closed loop in $C_S$. As its reasons, it notes that one backup step from any state of $C_S$ stays in $C_S$, and that the trial step under the desired input reveals the inputs that would leave $C_S$. The inclusions of part 1, the proofs, and the extension to arbitrary sets of states and inputs are derived here.
