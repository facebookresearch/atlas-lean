# Repeated reachability for zero-initializing three-counter machines

A deterministic three-counter machine has three counters with nonnegative integer values and a nonempty finite set of distinct instruction labels, including an entry label $\ell_0$ and a halt label. Each nonhalt label carries one instruction: increment one counter and jump to a specified label, or test one counter and jump to a specified label if it is zero, otherwise decrement it and jump to a specified label. All jump targets are machine labels. Each instruction leaves unmentioned counters unchanged, and the halt label has no successor. A configuration records the current label and all three counter values; a run successively follows the instructions.

An infinite run is space-bounded if there is a natural number $K$ such that every counter value at every step is less than $K$. The machine is bounded-strongly-cyclic if every infinite space-bounded run from any configuration visits $\ell_0$ infinitely often. It is zero-initializing if, for every triple $(n_1,n_2,n_3)$ of nonnegative integers, the run from $(\ell_0,n_1,n_2,n_3)$ reaches $(\ell_0,0,0,0)$ after finitely many steps, possibly zero. On inputs satisfying these two conditions, repeated reachability asks whether the run from $(\ell_0,0,0,0)$ is infinite and space-bounded.

## Depends on

None.

## Proof depends on

None.

## Sources

- Arnaud Sangnier, Nathalie Sznajder, Maria Potop-Butucaru and Sébastien Tixeuil, "Parameterized Verification of Algorithms for Oblivious Robots on a Ring", Formal Methods in Computer-Aided Design (FMCAD), 2017, doi:10.23919/FMCAD.2017.8102262; arXiv:1706.05193v1, Section 3, counter-machine model, pp. 8–9, and Theorem 3 proof sketch, p. 11; Appendix C, p. 22, for the return to the all-zero entry configuration.
