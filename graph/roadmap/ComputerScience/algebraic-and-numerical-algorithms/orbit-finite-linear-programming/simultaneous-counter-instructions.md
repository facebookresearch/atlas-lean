# Counter machines with simultaneous updates and zero tests

For a natural number $d$, let $K=\{1,\ldots,d\}$. A machine consists of a finite set $I$ of instructions. Each $i\in I$ assigns to every $k\in K$ either an integer or a test symbol $\mathsf{zero}$ distinct from every integer. The whole configuration is a vector in $\mathbb N^d$, with no separate control state.

An instruction $i$ takes $c$ to $c'$ when all coordinates satisfy their requirements at once:

- For $i(k)\in\mathbb Z$, require $c'(k)=c(k)+i(k)$ in the integers. A negative result is not a possible counter value.
- For $i(k)=\mathsf{zero}$, require $c(k)=c'(k)=0$. In contrast, the integer update $0$ leaves any value unchanged.

A run from $c_0$ to $c_f$ consists of $n\geq 0$ such steps with consecutive endpoints matching, starting at $c_0$ and ending at $c_f$. A run of length zero has equal endpoints. The instruction set may be empty. For $d=0$ the only configuration is the empty vector.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Ghosh, P. Hofman and S. Lasota, [*Orbit-finite linear programming*](https://arxiv.org/abs/2302.00802v4), §9, pp. 28–30, (41), the definition of $\mathrm{upd}(k)$ and (48). This page uses the integer update domain of the instruction definition and (48); the step clause immediately before (41) prints $\mathbb N$ instead of $\mathbb Z$.
