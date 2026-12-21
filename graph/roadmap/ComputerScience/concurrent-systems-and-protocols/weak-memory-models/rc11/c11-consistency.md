# Consistency of C11 candidate executions

Use the C11 model with an explicit SC order $S$. Let $N$ be the events accessing
locations declared non-atomic, not the set of non-atomic events. Use the derived
relations of [Synchronization and visibility in C11](c11-synchronization-and-visibility.md),
in particular $P=[F];\mathit{sb}$ and $Q=\mathit{sb};[F]$. Write $\operatorname{irr}(p)$
when $p$ contains no pair $(e,e)$.

A C11 candidate execution is *consistent* exactly when it is well formed and
satisfies all the following tests.

**Happens-before, coherence, read values and RMW atomicity:**

$$
\begin{aligned}
\mathrm{Hb}:&\quad \operatorname{irr}(\mathit{hb}),\\
\mathrm{Coh}:&\quad \operatorname{irr}((\mathit{rf}^{-1})^?;\mathit{mo};\mathit{rf}^?;\mathit{hb}),\\
\mathrm{Rf}:&\quad \operatorname{irr}(\mathit{rf};\mathit{hb}),\\
\mathrm{NaRf}:&\quad (\mathit{rf};[N])\subseteq\mathit{vis},\\
\mathrm{Rmw}:&\quad \operatorname{irr}(\mathit{rf}\cup(\mathit{mo};\mathit{mo};\mathit{rf}^{-1})
\cup(\mathit{mo};\mathit{rf})).
\end{aligned}
$$

The Rf test excludes a source write in the read's happens-before future.
NaRf requires visibility for reads of non-atomic locations. On an atomic
location, Rmw requires an RMW to read from its immediate predecessor in
modification order.

**Sequential consistency:**

$$
\begin{aligned}
\mathrm{S1}:&\quad \operatorname{irr}(S;\mathit{hb}),\\
\mathrm{S2}:&\quad \operatorname{irr}(S;P^?;\mathit{mo};Q^?),\\
\mathrm{S3}:&\quad \operatorname{irr}(S;\mathit{rf}^{-1};[\mathrm{SC}];\mathit{mo}),\\
\mathrm{S4}:&\quad \operatorname{irr}((S\setminus(\mathit{mo};S));\mathit{rf}^{-1};\mathit{hbl};[W]),\\
\mathrm{S5}:&\quad \operatorname{irr}(S;P;\mathit{fr}),\\
\mathrm{S6}:&\quad \operatorname{irr}(S;\mathit{fr};Q),\\
\mathrm{S7}:&\quad \operatorname{irr}(S;P;\mathit{fr};Q).
\end{aligned}
$$

## Depends on

- [C11 executions and event labels](c11-executions.md)
- [C11 candidate executions and well-formed witnesses](c11-candidate-executions.md)
- [Synchronization and visibility in C11](c11-synchronization-and-visibility.md)

## Sources

- M. Batty, A. F. Donaldson and J. Wickerson, [*Overhauling SC Atomics in C11 and OpenCL*](https://johnwickerson.github.io/papers/openclmm.pdf), POPL 2016, authors' copy dated 2015-11-04, §2.2, Definitions 6–7 ($N$ is their $\mathit{nal}$), §2.3, Definitions 8, 10 and 11 and the commentary on Rf, NaRf and Rmw, pp. 4–5 (all twelve tests, before the revisions in §3).
