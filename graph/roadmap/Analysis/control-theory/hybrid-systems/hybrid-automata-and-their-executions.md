# Hybrid automata and their executions

A hybrid automaton $H$ has a finite set $L$ of locations, a finite set $E$ of named edges and continuous state $x \in \mathbb{R}^n$, and
consists of

- an initial set $\mathrm{Init} \subseteq L \times \mathbb{R}^n$;
- for each location $\ell$, an invariant $\mathrm{Inv}(\ell) \subseteq \mathbb{R}^n$ and a flow condition, the differential inclusion
  given by a set $\mathrm{Flow}(\ell, x) \subseteq \mathbb{R}^n$ of permitted velocities at each $x \in \mathbb{R}^n$;
- for each edge $e$, a source location $\mathrm{src}(e)$, a target location $\mathrm{tgt}(e)$, a guard $\mathrm{Guard}(e) \subseteq
  \mathbb{R}^n$ and a reset relation giving a set $\mathrm{Reset}(e, x) \subseteq \mathbb{R}^n$ of post-jump values for each pre-jump
  value $x$.

Several edges may join the same pair of locations, with different guards and resets. The sets are arbitrary; in particular the
invariants need not be closed.

**Time steps.** A time step of duration $r \ge 0$ keeps the location $\ell$ fixed. A step of duration $0$ stays at a state $(\ell, x)$
with $x \in \mathrm{Inv}(\ell)$. An arc of duration $r > 0$ in $\ell$ is a map $x : [0, r] \to \mathbb{R}^n$, continuous on $[0, r]$,
with $x(t) \in \mathrm{Inv}(\ell)$ for every $t \in [0, r]$, both endpoints included, and differentiable at every $t \in (0, r)$
with $x'(t) \in \mathrm{Flow}(\ell, x(t))$; it is a time step from $(\ell, x(0))$ to $(\ell, x(r))$. Two
time steps that meet at a common state concatenate into a time step whose duration is the sum of theirs, so a time step of positive
duration follows finitely many arcs, and the joined curve need not be differentiable where two arcs meet.

**Jumps.** A jump along the edge $e$ goes from $(\mathrm{src}(e), x)$ to $(\mathrm{tgt}(e), y)$ when $x \in \mathrm{Guard}(e)$,
$y \in \mathrm{Reset}(e, x)$ and $y \in \mathrm{Inv}(\mathrm{tgt}(e))$. The pre-jump value $x$ need not lie in
$\mathrm{Inv}(\mathrm{src}(e))$.

**Executions.** A finite execution from a state $s$ to a state $t$ is a finite sequence of blocks, each an optional time step followed
by a jump, ending with an optional time step; an omitted time step leaves the state unchanged. A state $t$ is *reachable* when some
finite execution from a state of $\mathrm{Init}$ ends at $t$. Every initial state is reachable, by the empty execution, even if it lies
outside the invariant of its location.

The timed transition system of $H$ has states $L \times \mathbb{R}^n$, a transition labelled $r$ for each time step of duration $r$ and a
transition labelled $e$ for each jump along the edge $e$. A finite execution connects two states exactly when a finite path of this
labelled transition system does ([executions are timed paths](executes-iff-timed-path.md)), so a state is reachable in $H$ exactly when
it is reachable from $\mathrm{Init}$ in it ([reachability in the timed transition system](reachable-iff-timed-path.md)).

## Sources

- What's Decidable About Hybrid Automata? — T. A. Henzinger, P. W. Kopke, A. Puri, P. Varaiya, UC Berkeley Memorandum UCB/ERL M98/22 (preliminary version STOC 1995). <https://www2.eecs.berkeley.edu/Pubs/TechRpts//1998/ERL-98-22.pdf> Section 2 (rectangular automata: a directed multigraph with vertex labels for initial, invariant and flow conditions and edge labels for pre- and post-conditions and reset variables); this page's invariant, flow, guard and reset sets are arbitrary rather than rectangular. The source's model uses only states that satisfy their invariants and follows a single smooth arc in each time transition of positive duration; on this page initial states and pre-jump values need not satisfy their invariants, and a time step may join several arcs with no derivative required where they meet.
- Safety Verification of Hybrid Systems Using Barrier Certificates — S. Prajna, A. Jadbabaie, HSCC 2004, Section 3 (hybrid system description). <https://web.mit.edu/~jadbabai/www/papers/hscc04_2.pdf> Its well-posedness assumption requires initial states and both endpoints of every jump to satisfy their location invariants; on this page only the post-jump value must.
