# Active set and renewable resource load

Let $I$ be a finite set of nonpreemptive activities. Activity $i\in I$ starts at a real time $S_i$ and has real duration $p_i\ge 0$. While it runs, it uses a constant amount $b_{ik}\ge 0$ of each renewable resource $k$, measured in real units.

At a real time $t$, the **active set** $A_t$ and the **load** $D_k(t)$ of resource $k$ are

$$
A_t=\{i\in I:S_i\le t<S_i+p_i\},\qquad D_k(t)=\sum_{i\in A_t} b_{ik}.
$$

The interval of execution includes its start but not its end. A zero-duration activity is never active. An empty active set gives load zero, including when there are no activities.

## Depends on

- A finite set, half-open intervals of real numbers and finite sums of real numbers.

## Proof depends on

None. These are definitions.

## Sources

- The real-time convention and both formulas come from the first paragraph of the original problem *Event-time checks for resource feasibility*. Real times and nonnegative real demands are conventions of this problem, not an attribution to the paper below.
- O. Koné, C. Artigues, P. Lopez and M. Mongeau, [*Event-based MILP models for resource-constrained project scheduling problems*](https://www.math.univ-toulouse.fr/~mongeau/COR-authors.pdf), author version hosted by Marcel Mongeau (separate pagination), §1.1, pp. 3–4, (2), for the half-open active set and capacity constraint on the integer horizon.
- O. Koné, C. Artigues, P. Lopez and M. Mongeau, *Event-based MILP models for resource-constrained project scheduling problems*, *Computers & Operations Research* 38(1) (2011), 3–13, DOI 10.1016/j.cor.2009.12.011 (not read; unverified).
