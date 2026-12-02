# Non-conflicting operations may execute in either order

Operations that do not conflict on registers can be run concurrently or in either order without changing the result; renaming storage removes the write-after-read and write-after-write conditions, leaving only true dependences.

**Theorem.** In the register-operation model of register conflicts and data hazards, let $b$ and $c$ be two assignment operations (not decisions) of a decision-free segment that do not conflict, that is $R(b) \cap D(c) = R(c) \cap D(b) = R(b) \cap R(c) = \varnothing$. Then $b$ and $c$ may be executed concurrently, or in either order, asynchronously, and the execution remains equivalent to sequential execution, in the sense that the sequence of register contents is the same as in the sequential case.

Conversely, under the model's assumptions (no two instructions compute identical values, no algebraic identities between different functions), if $b$ and $c$ conflict, executing them concurrently or out of program order generally changes a value read by one of them or the final content of a common destination register. So the precedes relation, the transitive closure of the conflict relation restricted to program order, is exactly the order an equivalent execution must respect.

**Removing artificial conflicts.** If every operation's result is buffered (renamed) before later operations are examined, the conditions $R(c) \cap D(b) = \varnothing$ and $R(b) \cap R(c) = \varnothing$ need not be enforced, and $P(s_i, s_j)$ reduces to $i < j$ and $R(s_i) \cap D(s_j) \neq \varnothing$. The condition $R(b) \cap D(c) = \varnothing$ can never be dropped: it records a flow of a value from $b$ to $c$. Register renaming in superscalar processors, by mapping logical registers to physical registers or to reorder-buffer entries, eliminates the WAR and WAW hazards and leaves only true RAW dependences; Tomasulo's tagged forwarding in the IBM System/360 Model 91 is an early instance.

*Boundaries.* The sufficiency is the classical observation of Bernstein and Keller for operations on disjoint registers; the converse is a modelling assumption that a conflict matters, adopted because an execution that happens to store the same value would violate the model's assumptions. The statement covers register operations only; loads and stores to memory need their own disambiguation, and branches require speculation and recovery (see precise interrupts and in-order retirement).

## Depends on

- [Register conflicts and data hazards](register-conflicts-and-data-hazards.md)

## Proof depends on

- [Register conflicts and data hazards](register-conflicts-and-data-hazards.md)

## Expansion

Why non-conflicting operations commute (the formal proofs are in Keller's cited work): (1) $c$ reads only registers in $D(c)$, none of which $b$ writes, since $R(b) \cap D(c) = \varnothing$; so $c$ computes the same value whether or not $b$ has run. (2) Symmetrically $b$ reads the same values whether or not $c$ has run, since $R(c) \cap D(b) = \varnothing$. (3) $b$ and $c$ write disjoint registers, since $R(b) \cap R(c) = \varnothing$, so the final contents of $R(b) \cup R(c)$ do not depend on which store happens last, and no other register is written by either. (4) Hence every interleaving of the reads and writes of $b$ and $c$ yields the same register contents as the sequential order. For renaming: if $b$'s result goes to a fresh buffer that later operations read in place of the architectural register, then a later $c$ writing a register in $D(b)$ or $R(b)$ no longer overwrites anything $b$ reads or produces, which removes steps (2) and (3); step (1) cannot be removed, because $c$ needs $b$'s value.

## Sources

- R. M. Keller, "Look-ahead processors", *ACM Computing Surveys* 7(4) (December 1975), 177–195, doi:[10.1145/356654.356657](https://doi.org/10.1145/356654.356657), section "Theoretical Basis" (pp. 180–181): the sufficiency of no-conflict(b, c) for concurrent or either-order execution equivalent to sequential execution, credited to Bernstein and given formal treatment in Keller's 1973 *J. ACM* papers, and the argument that the condition is generally necessary; section on buffering (pp. 184–185): buffering removes the range conditions, while $R(b) \cap D(c) = \varnothing$ can never be removed.
- J. E. Smith and G. S. Sohi, "The microarchitecture of superscalar processors", *Proceedings of the IEEE* 83(12) (1995), 1609–1624, doi:[10.1109/5.476078](https://doi.org/10.1109/5.476078), Section 3.2 ("Instruction Decoding, Renaming, and Dispatch"), closing summary: register renaming eliminates artificial dependences due to WAW and WAR hazards, leaving only the true RAW register dependences.
- R. M. Tomasulo, "An efficient algorithm for exploiting multiple arithmetic units", *IBM Journal of Research and Development* 11(1) (1967), 25–33, doi:[10.1147/rd.111.0025](https://doi.org/10.1147/rd.111.0025): tag-based forwarding over the common data bus (the scheme Keller's forwarding section re-describes).
