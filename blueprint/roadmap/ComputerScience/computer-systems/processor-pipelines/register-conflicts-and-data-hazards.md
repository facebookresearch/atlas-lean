# Register conflicts and data hazards

Two operations conflict when one writes a register the other reads or writes; for an earlier operation $b$ and a later operation $c$ the three cases are the read-after-write, write-after-read and write-after-write hazards.

**Operations.** Consider a program segment whose statements are register assignments $i \leftarrow F_h(j,k)$ (a function $F_h$ of registers $j,k$ stored into register $i$), tests $\text{if } G_h(j) \text{ then goto } s'$, unconditional jumps, and exits; a load is modelled as an assignment with no register arguments. An *operation* is an executed instance of a statement. Its *domain* $D(b)$ is the set of registers it reads and its *range* $R(b)$ the set it writes: for $i \leftarrow F_h(j,k)$, $D(b) = \{j,k\}$ and $R(b) = \{i\}$; for a test of $G_h(j)$, $D(b) = \{j\}$ and $R(b) = \varnothing$.

**Conflict.** Two different operations $b, c$ *conflict* if

$$R(b) \cap D(c) \neq \varnothing \quad\text{or}\quad R(c) \cap D(b) \neq \varnothing \quad\text{or}\quad R(b) \cap R(c) \neq \varnothing .$$

The relation is symmetric. Given the program order $s_1, s_2, \dots, s_k$, put $P(s_i, s_j)$ when $i < j$ and $s_i, s_j$ conflict; the *precedes* relation is the transitive closure of $P$, the order that every execution equivalent to sequential execution must respect.

**Hazard names.** For $b$ before $c$ in program order:

- $R(b) \cap D(c) \neq \varnothing$ is a *read-after-write* (RAW) hazard, a *true dependence*: $c$ must read the value $b$ writes.
- $D(b) \cap R(c) \neq \varnothing$ is a *write-after-read* (WAR) hazard: $c$ may not overwrite the register before $b$ has read the old value.
- $R(b) \cap R(c) \neq \varnothing$ is a *write-after-write* (WAW) hazard: the two updates must appear to happen in program order.

WAR and WAW hazards are *artificial dependences*: they come from reusing a storage name, not from the flow of values.

*Example.* In the sequence `lw r8,(r3)`; `add r3,r3,4`; `lw r9,(r3)`; ...; `move r3,r7`, the `add` and the second `lw` form a RAW hazard on `r3`, the first `lw` and the `add` a WAR hazard, and the `add` and the final `move` a WAW hazard.

*Boundaries.* The definition concerns registers named explicitly by the instructions; dependences through memory addresses, which are known only at run time, and control dependences on branches are separate matters. The source model also assumes that no two instructions compute identical values and that different functions satisfy no algebraic identities, so that a conflict can be relied on to change the result.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. M. Keller, "Look-ahead processors", *ACM Computing Surveys* 7(4) (December 1975), 177–195, doi:[10.1145/356654.356657](https://doi.org/10.1145/356654.356657); open copy on a University of Illinois course page: <https://courses.grainger.illinois.edu/ece511/Fa2003/papers/Keller.1975.CSUR.pdf>. Section "Theoretical Basis" (pp. 179–181): the statement forms, domain and range registers, the definition of conflict(b, c), and the precedes relation as the transitive closure of P (Figs. 3–4); Assumptions 1–3 and 8.
- J. E. Smith and G. S. Sohi, "The microarchitecture of superscalar processors", *Proceedings of the IEEE* 83(12) (1995), 1609–1624, doi:[10.1109/5.476078](https://doi.org/10.1109/5.476078); open author copy (accepted manuscript dated 20 August 1995, section numbering as in the journal): <https://jes.ece.wisc.edu/papers/superscalar.pdf>. Section 2 ("Program Representation, Dependences and Parallel Execution") and Fig. 2: true dependences as RAW hazards, artificial dependences from WAR and WAW hazards, and the `r3` example.
