# Synchronization and visibility in C11

For a C11 candidate execution, compose relations in path order: $p;q$ follows
$p$ and then $q$. Write $[B]$ for the identity on $B\subseteq E$, $p^{-1}$ for
the converse, $p^?$ for the reflexive closure on $E$ and $p^+$ for the transitive
closure. Let $L$ relate two non-fence events when they access the same location.

The acquire and release sets are

$$
\begin{aligned}
\mathit{acq}&=\mathrm{ACQ}\cup\mathrm{AR}\cup(\mathrm{SC}\cap(R\cup F)),\\
\mathit{rel}&=\mathrm{REL}\cup\mathrm{AR}\cup(\mathrm{SC}\cap(W\cup F)).
\end{aligned}
$$

Write $P=[F];\mathit{sb}$ for sequencing from a fence and
$Q=\mathit{sb};[F]$ for sequencing to one. In the release sequence, a later
write qualifies if it belongs to the head's thread or is an RMW, and no
intervening write in modification order fails that test. With $D$ the relation
for this test, the release sequence and synchronizes-with relations are

$$
\begin{aligned}
D &= \mathit{thd}\cup(E\times(R\cap W)),\\
\mathit{rs} &= (\mathit{mo}\cap D)\setminus((\mathit{mo}\setminus D);\mathit{mo}),\\
\mathit{sw} &= ([\mathit{rel}];P^?;[A\cap W];\mathit{rs}^?;\mathit{rf};
[R\cap A];Q^?;[\mathit{acq}])\setminus\mathit{thd}.
\end{aligned}
$$

Thus synchronization can use a write itself or a member of its release sequence,
with optional fence steps at either end. Happens-before includes a step from
each initial event to each non-initial event. Define happens-before, its
same-location part, visibility and from-read by

$$
\begin{aligned}
\mathit{hb} &= (\mathit{sb}\cup(I\times(E\setminus I))\cup\mathit{sw})^+,\\
\mathit{hbl} &= \mathit{hb}\cap L,\\
\mathit{vis} &= ((W\times R)\cap\mathit{hbl})\setminus(\mathit{hbl};[W];\mathit{hb}),\\
\mathit{fr} &= \mathit{rf}^{-1};\mathit{mo}.
\end{aligned}
$$

## Depends on

- [C11 executions and event labels](c11-executions.md)
- [C11 candidate executions and well-formed witnesses](c11-candidate-executions.md)

## Sources

- M. Batty, A. F. Donaldson and J. Wickerson, [*Overhauling SC Atomics in C11 and OpenCL*](https://johnwickerson.github.io/papers/openclmm.pdf), POPL 2016, authors' copy dated 2015-11-04, §2.2, Definition 6 and §2.3, Definitions 8 and 10 with commentary, pp. 4–5. Here $P,Q,D$ denote the paper's $\mathit{Fsb},\mathit{sbF},\mathit{rs}'$.
