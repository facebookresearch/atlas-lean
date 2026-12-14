# Hybrid automata and their executions

A closed-invariant hybrid automaton has finite sets $L$ of locations and $E$ of named edges,
and a nonnegative integer dimension $n$. Its state space is the full product
$L \times \mathbb{R}^n$. Its data are:

- an initial set $\mathrm{Init} \subseteq L \times \mathbb{R}^n$;
- for each location $\ell$, an invariant $\mathrm{Inv}(\ell) \subseteq \mathbb{R}^n$ and,
  for each continuous state $x$, a set $\mathrm{Flow}(\ell,x) \subseteq \mathbb{R}^n$ of permitted
  velocities (a singleton for an ordinary differential equation);
- for each edge $e$, a source $s(e)$, a target $t(e)$, a guard $\mathrm{Guard}(e) \subseteq \mathbb{R}^n$,
  and, for each pre-jump coordinate $x$, a set $\mathrm{Reset}(e,x) \subseteq \mathbb{R}^n$
  of possible post-jump coordinates.

The sets need not be rectangular, and the invariant sets need not be topologically closed.
Distinct edges may have the same source and target.

A time step keeps the location fixed. A step of duration zero stays at a state satisfying its
location invariant. For $r>0$, a single arc $\gamma$ is continuous on $[0,r]$, satisfies the
invariant at every time of $[0,r]$, including both endpoints, and has
$\dot\gamma(\tau) \in \mathrm{Flow}(\ell,\gamma(\tau))$ for every $0<\tau<r$.
It takes $(\ell,\gamma(0))$ to $(\ell,\gamma(r))$ in time $r$. Time steps may be concatenated
at a shared state, adding their durations; no derivative is required at a join.

A jump along $e$ takes $(s(e),x)$ to $(t(e),y)$ when $x \in \mathrm{Guard}(e)$,
$y \in \mathrm{Reset}(e,x)$, and $y \in \mathrm{Inv}(t(e))$. There is no separate source-invariant
condition on a jump. A finite execution consists of zero or more blocks, each an optional time
step followed by a jump, and then an optional final time step. Omitting a dwell is not the same as
requiring a legal zero-duration step. Reachable states are endpoints of these executions from
$\mathrm{Init}$. In particular, the empty execution reaches any initial state, even one outside
its location invariant.

The timed transition system uses the same states. Its labels distinguish durations from edge
identifiers, and its transitions are exactly the corresponding time steps and jumps. The
[execution–path equivalence](executes-iff-timed-path.md) gives the
[reachability equivalence](reachable-iff-timed-path.md) for finite paths from the initial set.
This does not impose a semantics for infinite or Zeno executions.

## Sources

- T. A. Henzinger, P. W. Kopke, A. Puri and P. Varaiya, *What's Decidable About Hybrid Automata?*,
  [UC Berkeley Memorandum UCB/ERL M98/22](https://www2.eecs.berkeley.edu/Pubs/TechRpts//1998/ERL-98-22.pdf),
  §2, for the multigraph and time/edge transition model in the rectangular case. Its rectangular
  sets, invariant-state restriction, and smooth positive time arcs are not assumed here.
- S. Prajna and A. Jadbabaie, *Safety Verification of Hybrid Systems Using Barrier Certificates*,
  [HSCC 2004](https://web.mit.edu/~jadbabai/www/papers/hscc04_2.pdf), §2, for the differential inclusion
  and relational jump model. Their well-posedness convention requires initial states and both jump
  endpoints to satisfy the invariant; the definition here does not require this of initial states
  or jump sources.
