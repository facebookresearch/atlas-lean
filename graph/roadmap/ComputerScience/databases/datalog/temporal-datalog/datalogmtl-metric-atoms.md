# Metric atoms of datalogMTL

Fix a countably infinite list of predicate symbols of specified arities. An individual term is a variable or a constant. Starting with a [relational atom](../rule-atom.md) $P(\tau_1,\ldots,\tau_m)$ or $\top$, form new atoms by applying a future or past box ($\Box^+_\rho$, $\Box^-_\rho$), a future or past diamond ($\Diamond^+_\rho$, $\Diamond^-_\rho$), or the binary operators until ($\mathcal U_\rho$) and since ($\mathcal S_\rho$).

Here $\rho$ is a [datalogMTL range](datalogmtl-intervals-and-ranges.md).

An interpretation specifies the truth of each predicate on each tuple from a nonempty individual domain at each time $t\in\mathbb R$. Fix an assignment of individuals to terms that sends each constant to itself. A relational atom is true of its assigned tuple exactly when the interpretation makes it so at $t$; $\top$ is always true. With the same assignment throughout:

- $\Box^+_\rho A$ and $\Diamond^+_\rho A$ require $A$ at every, respectively at some, $s$ with $s-t\in\rho$. The past operators use $t-s\in\rho$ instead.
- $A\,\mathcal U_\rho\,B$ requires a time $u$ with $u-t\in\rho$ at which $B$ holds, with $A$ true at every $s\in(t,u)$. $A\,\mathcal S_\rho\,B$ holds at $t$ if and only if there is a time $u$ such that $t-u\in\rho$, $B$ holds at $u$, and $A$ holds at every $s\in(u,t)$.

## Depends on

- [First-order rule atoms](../rule-atom.md)
- [DatalogMTL intervals and ranges](datalogmtl-intervals-and-ranges.md)

## Proof depends on

None (definition).

## Expansion

Separate the recursive syntax of metric atoms from the truth relation. The latter uses a fixed assignment throughout and evaluates until and since at strictly intermediate times.

## Sources

- S. Brandt, E. Güzel Kalaycı, V. Ryzhikov, G. Xiao and M. Zakharyaschev, [“Querying Log Data with Metric Temporal Logic”](https://doi.org/10.1613/jair.1.11229), *Journal of Artificial Intelligence Research* 62 (2018), §2, pp. 834–835 (intervals, grammar and satisfaction), and p. 836 (punctual ranges).
