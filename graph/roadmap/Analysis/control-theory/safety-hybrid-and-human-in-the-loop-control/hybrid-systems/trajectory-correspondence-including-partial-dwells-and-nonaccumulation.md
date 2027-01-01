# Trajectory correspondence including partial dwells and nonaccumulation

Use the [sample-and-hold clock block](normal-form-of-a-complete-sample-and-hold-clock-block.md)
with period $h>0$, deterministic plant flow $\phi$ and no disturbance. Assume that
for each sampled state and held input encountered the unique plant flow exists on
$[0,h]$. Given the plant state and controller memory $(x_0,z_0)$ **before** the initial
update, define the discrete closed loop by

$$
y_k=y(x_k),\qquad u_k=\kappa(z_k,y_k),\qquad
z_{k+1}=g(z_k,y_k),\qquad x_{k+1}=f_h(x_k,u_k)=\phi_h(x_k,u_k)
\quad(k\ge 0).
$$

Initialize the hybrid automaton at $(x_0,z_1,u_0,0)$. This initial update is not a
jump. Consider maximal executions in which time progresses: the execution does not
stop or stall before taking the next enabled jump.

The jumps occur exactly at $kh$ for integers $k\ge 1$. The two states at such a time,
in the order plant, memory, held input, clock, are

$$
(x_k,z_k,u_{k-1},h)\quad\text{before},\qquad
(x_k,z_{k+1},u_k,0)\quad\text{after}.
$$

Thus the original pair $(x_0,z_0)$ followed by the pre-jump plant and memory pairs is
precisely the discrete trajectory. Conversely, every such trajectory gives a maximal
time-progressing execution, unique up to subdivision of its dwells. On dwell $k\ge 0$,
at time $kh+s$ for $0\le s\le h$, its state is

$$
(\phi_s(x_k,u_k),z_{k+1},u_k,s).
$$

This includes the state after the update at the left end and before the jump at the
right end. A finite prefix may end after any part of this dwell, including just before
the jump. Each complete dwell lasts $h$, so the execution is not Zeno. It makes exactly
$\lfloor T/h\rfloor$ jumps in $[0,T]$ for $T\ge 0$.

For any plant constraint $K\subseteq\mathbb R^n$, the plant stays in $K$ at every time
if and only if $\phi_s(x_k,u_k)\in K$ for every integer $k\ge 0$ and every $s\in[0,h]$.
Checking just the sampled states does not in general suffice.

## Depends on

- [Normal form of a complete sample-and-hold clock block](normal-form-of-a-complete-sample-and-hold-clock-block.md)
- [Hybrid automata and their executions](hybrid-automata-and-their-executions.md): a finite execution can end in a partial dwell.
- [Infinite and Zeno executions of a hybrid automaton](infinite-and-zeno-executions.md): include both sides of a jump.
- [Sampling a continuous-time flow into discrete dynamics](../discrete-time-systems-and-safety/sampling-a-continuous-time-flow-into-discrete-dynamics.md)
- [Closed-loop composition of plant and controller as discrete dynamics](../discrete-time-systems-and-safety/closed-loop-composition-of-plant-and-controller-as-discrete.md)
- [Natural-valued floor and ceiling](../../../../Algebra/ordered-algebraic-structures/archimedean-and-floor/natural-valued-floor-and-ceiling/statement.md)

## Proof depends on

- [An execution is not Zeno exactly if it jumps finitely often in bounded time](finitely-many-jumps-in-bounded-time.md)

## Sources

- E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed., Springer, 1998,
  Section 2.10, Definition 2.10.1 (p. 72) (not read; unverified): the sampled system $f_h$.
  <http://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf>

The agreement at sample times and the reconstruction between them are derived here.
