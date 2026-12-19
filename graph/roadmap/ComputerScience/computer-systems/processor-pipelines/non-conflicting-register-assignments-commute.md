# Non-conflicting register assignments commute

Let $b$ and $c$ be two register assignments. For each assignment $a$, let $D(a)$ be its read set, $R(a)$ its singleton write set and $T_a$ its state update. Suppose that $b$ and $c$ do not conflict:

$$
R(b) \cap D(c) = \varnothing, \qquad
R(c) \cap D(b) = \varnothing, \qquad
R(b) \cap R(c) = \varnothing.
$$

Then for every incoming register state $s$, the two orders give the same final state:

$$
T_c(T_b(s)) = T_b(T_c(s)).
$$

The read sets may overlap. The equality compares the states after both assignments, not the intermediate states or the timing of individual reads and writes.

## Depends on

- [Register assignments as state updates](register-assignments-as-state-updates.md)
- [Register conflicts and data hazards](register-conflicts-and-data-hazards.md)

## Proof depends on

- [Register assignments as state updates](register-assignments-as-state-updates.md)

## Sources

- S. Foster, F. Zeyda and J. Woodcock, [*Unifying heterogeneous state-spaces with lenses*](https://www-users.cs.york.ac.uk/~simonf/simon-foster/assets/pdf/ICTAC2017.pdf), ICTAC 2016, authors' version, printed p. 3, Table 2, law LP6 (distinct destinations, each absent from the other expression's free variables), and p. 15, Theorem 16, law ASN3 (exchange). See also Definition 4 and the function example on p. 8 (independent locations) and Definition 11 on p. 12 (invariance under updates). [Published edition](https://doi.org/10.1007/978-3-319-46750-4_17) (not read; unverified).
- Earlier formulation in terms of register conflicts: R. M. Keller, [*Look-ahead processors*](https://doi.org/10.1145/356654.356657), *ACM Computing Surveys* 7(4), 1975, p. 180, Assumption 1 (not read; unverified).
