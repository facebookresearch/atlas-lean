# Mean fixation probability of a process on mutant sets

For a real matrix $P$ indexed by
the sets of vertices of a finite vertex set $V$, the average $\frac{1}{N} \sum_v \Phi_{\{v\}}$ over
the $N$ vertices of $\Phi_{\{v\}}$ (`BdDbMoran.fixationProbFrom P {v}`), the limit as
$n \to \infty$ of $P^n(\{v\}, V)$. Where the limit does not exist, $\Phi_{\{v\}}$ is an
unspecified value, and $x / 0$ is read as $0$, so an empty vertex set gives $0$. When $P$ is a
stochastic matrix under which $V$ is absorbing, $\Phi_{\{v\}}$ is the probability that a single
mutant at $v$ takes over, and the average is the fixation probability of a single mutant placed
at a uniformly random vertex; with one vertex $v$, $\{v\} = V$ and the average is $1$.

## Sources

- introduced here, for the mean fixation probability $\Phi_1$ of F. Alcalde Cuesta, G. Guerberoff and Á. Lozano Rojo, "Absorption and fixation times for evolutionary processes on graphs", R. Soc. Open Sci. 13 (2026) 260131, numbering of arXiv:2601.09737v1 (the version read), Section 2, which is stated there for the Moran process and the two proliferation processes.
