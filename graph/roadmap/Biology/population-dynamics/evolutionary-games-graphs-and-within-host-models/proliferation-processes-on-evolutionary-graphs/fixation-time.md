# Fixation time of a process on mutant sets

For a real matrix $P$ indexed by the sets of
vertices of a finite vertex set $V$ and a set $S$, the sum
$\sum_{t \ge 0} (1 - P^t(S, V) / \Phi_S)$, where $\Phi_S$ (`BdDbMoran.fixationProbFrom P S`) is
the limit as $n \to \infty$ of $P^n(S, V)$, with an unspecified value where the limit does not
exist. The sum is read as $0$ unless the series converges absolutely, and $x / 0$ is read as $0$;
when $\Phi_S = 0$ the terms are $1$ and the value is $0$. When $P$ is a stochastic matrix under
which $\emptyset$ and $V$ are absorbing, the process started at $S$ is absorbed with probability
$1$ and $\Phi_S > 0$, the term of index $t$ is the probability $P(\tau > t \mid \text{fixation})$
that the process started at $S$ has not reached $V$ by step $t$, given that it reaches $V$, and
the sum is the mean $E[\tau \mid \text{fixation}]$ of the absorption time given fixation.

## Sources

- introduced here, for the fixation time $T_S$ of F. Alcalde Cuesta, G. Guerberoff and Á. Lozano Rojo, "Absorption and fixation times for evolutionary processes on graphs", R. Soc. Open Sci. 13 (2026) 260131, numbering of arXiv:2601.09737v1 (the version read), Section 2, which is stated there for the Moran process and the two proliferation processes.
