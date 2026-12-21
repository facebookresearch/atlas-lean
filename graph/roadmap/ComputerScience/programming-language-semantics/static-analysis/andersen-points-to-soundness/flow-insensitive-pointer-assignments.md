# Flow-insensitive pointer assignment problems

A problem consists of a finite set $X$ of variables and a set $A$ of assignments. The input records neither the order of the assignments nor control flow between them.

For $p,q \in X$, write $\&q$ for the address of $q$ and ${*}^d p$ for $p$ dereferenced $d$ times, with ${*}^0 p = p$. In the finite-memory problem the allowed assignments are

$${*}^d p := \&q \qquad\text{and}\qquad {*}^d p := {*}^e q,$$

where $d$ and $e$ are nonnegative integers. The dynamic-memory problem also allows ${*}^d p := \mathtt{malloc}()$, which assigns the address of a newly allocated cell. Neither $X$ nor $A$ is required to be nonempty.

## Sources

- S. Blackshear, B.-Y. E. Chang, S. Sankaranarayanan and M. Sridharan, [*The Flow-Insensitive Precision of Andersen's Analysis in Practice*](https://plv.colorado.edu/bec/papers/sas11-ptaprecision.pdf), SAS 2011, §2, author copy, PDF p. 3 (input and assignment forms for finite and dynamic memory).
