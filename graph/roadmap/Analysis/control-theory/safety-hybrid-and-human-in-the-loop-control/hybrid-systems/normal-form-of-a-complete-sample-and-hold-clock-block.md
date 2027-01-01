# Normal form of a complete sample-and-hold clock block

Fix a sampling period $h>0$. The plant state $x\in\mathbb R^n$, controller memory
$z\in\mathbb R^m$ and held input $u\in\mathbb R^r$ are real vectors. Let $y(x)$ be
the observation, $g(z,y)$ the new memory and $\kappa(z,y)$ the new input. There is no
disturbance. Write $F(x,u)$ for the permitted plant velocities. For a constant input
$u$, let $s\mapsto\phi_s(x,u)$ be the unique plant solution starting at $x$, continuous
on its closed time interval and satisfying $\dot x\in F(x,u)$ in the interior. Assume
it exists through $h$ from every sampled state and input considered, with uniqueness
also on subintervals when restarted from a state reached there. Write
$f_h(x,u)=\phi_h(x,u)$.

Use a hybrid automaton with one location and coordinates $(x,z,u,c)$. During a dwell
$\dot x\in F(x,u)$, $\dot z=0$, $\dot u=0$, and $\dot c=1$.
The invariant is $c\le h$, including at both ends of a dwell. The only edge has guard
$c=h$ and simultaneous reset

$$
(x,z,u,h)\longmapsto (x,g(z,y(x)),\kappa(z,y(x)),0).
$$

Both controller outputs use the memory before the reset. A complete block consists of
an optional dwell followed by one jump. A dwell may be subdivided into finitely many
flow segments joined at common states.

Given the plant and memory pair $(x,z)$ just before sampling, put

$$
z^+=g(z,y(x)),\qquad u^+=\kappa(z,y(x)),\qquad x'=f_h(x,u^+).
$$

From the state $(x,z^+,u^+,0)$ just after sampling, a complete block exists. Every such
block has duration $h$ and, up to subdivision, the same trajectory. At elapsed time
$0\le s\le h$ its state on the dwell, using the pre-jump value at $s=h$, is

$$
(\phi_s(x,u^+),z^+,u^+,s).
$$

The jump therefore takes $(x',z^+,u^+,h)$ to
$(x',g(z^+,y(x')),\kappa(z^+,y(x')),0)$. Every initial part of the displayed dwell
is a legal time step. Neither an omitted dwell nor a zero-duration step enables this
jump from the state just after sampling.

## Depends on

- [Hybrid automata and their executions](hybrid-automata-and-their-executions.md): use closed intervals for the invariant and allow finite concatenations of time steps.
- [Sampling a continuous-time flow into discrete dynamics](../discrete-time-systems-and-safety/sampling-a-continuous-time-flow-into-discrete-dynamics.md)
- [Closed-loop composition of plant and controller as discrete dynamics](../discrete-time-systems-and-safety/closed-loop-composition-of-plant-and-controller-as-discrete.md): use no disturbance.

## Proof depends on

- [Both endpoints of a time step satisfy the invariant](endpoint-mem.md)
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): apply it to the clock and each held coordinate on a single segment.

## Sources

- E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed., Springer, 1998,
  Section 2.10, Definition 2.10.1 (p. 72) (not read; unverified): the sampled system $f_h$.
  <http://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf>

The block description is derived here.
