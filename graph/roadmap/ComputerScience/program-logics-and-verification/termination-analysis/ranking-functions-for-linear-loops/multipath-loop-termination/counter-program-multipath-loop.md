# Multipath loop associated to a counter program

For a counter program with $r$ counters and $m$ instructions, the loop has $r+1$ variables: a location $p$ and a vector $x$ of $r$ counter coordinates. All take values in the same domain $D\in\{\mathbb Z,\mathbb Q,\mathbb R\}$. Write $p',x'$ for the new values and $e_i$ for the $i$th unit vector.

Visit the instructions in label order. Each path contributed at label $j$ requires $p=j$.

- An increment of counter $i$ contributes one path with $p'=j+1$ and $x'=x+e_i$. A decrement contributes one with $p'=j+1$ and $x'=x-e_i$.
- A test of counter $i$ with targets $u,v$ contributes two paths. One additionally requires $x_i\ge 1$ and sets $p'=u$; the other requires $x_i\le 0$ and sets $p'=v$. Both set $x'=x$.

The halt label contributes no path. The paths as displayed in the survey have no other guards. In particular the test has no branch for $0<x_i<1$, and a decrement has no positivity test. The vector notation takes coordinates not assigned by an instruction to retain their values.

**Guarded version.** For the simulation, this page imposes the nonnegativity condition from valid configurations as follows. Add $x_\ell\ge 0$ for every $1\le\ell\le r$ to every path guard. On a decrement of counter $i$, also require $x_i\ge 1$. Keep the location tests, the two test branches and all updates as above. These extra inequalities are not in the survey's displayed paths.

## Depends on

- [Valid executions of counter programs with separate tests](valid-counter-program-executions.md)
- [Linear-constraint loops](../linear-constraint-loops.md)
- [Termination problems for multipath linear-constraint loops](multipath-termination-problems.md)

## Proof depends on

None.

## Sources

- A. M. Ben-Amram, S. Genaim, J. Ouaknine and J. Worrell, *Termination Analysis of Linear-Constraint Programs*, [survey, arXiv:2509.06752v3](https://arxiv.org/pdf/2509.06752v3), §2.3.3, p. 17 (instruction effects) and §3.3, p. 38 (the path construction following Theorem 3.7). The displayed paths there omit unchanged coordinates; the convention here writes them into the affine assignment. The order of the path list is local.
