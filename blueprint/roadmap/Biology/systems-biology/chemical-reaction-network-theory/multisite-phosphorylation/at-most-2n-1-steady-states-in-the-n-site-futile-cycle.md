# At most 2n − 1 positive steady states of the n-site futile cycle

Let $n \ge 1$. The $n$-site sequential distributive phosphorylation–dephosphorylation cycle has the $3n + 3$ species $S_0, \dots, S_n$, $ES_0, \dots, ES_{n-1}$, $FS_1, \dots, FS_n$, $E$ and $F$, and the $6n$ reactions, for $j = 0, \dots, n - 1$,

$$S_j + E \xrightarrow{k_{\mathrm{on}_j}} ES_j \xrightarrow{k_{\mathrm{off}_j}} S_j + E, \quad ES_j \xrightarrow{k_{\mathrm{cat}_j}} S_{j+1} + E, \quad S_{j+1} + F \xrightarrow{l_{\mathrm{on}_j}} FS_{j+1} \xrightarrow{l_{\mathrm{off}_j}} S_{j+1} + F, \quad FS_{j+1} \xrightarrow{l_{\mathrm{cat}_j}} S_j + F,$$

with mass-action kinetics. For all positive values of the $6n$ rate constants and all positive totals $E_{tot}$, $F_{tot}$, $S_{tot}$, the set of states whose concentrations are all positive, at which the mass-action vector field vanishes, and whose conserved totals $[E] + \sum_j [ES_j]$, $[F] + \sum_j [FS_{j+1}]$ and $\sum_i [S_i] + \sum_j [ES_j] + \sum_j [FS_{j+1}]$ are $E_{tot}$, $F_{tot}$ and $S_{tot}$ has at most $2n - 1$ elements; in particular it is finite.

## Remarks

Wang and Sontag (2008, Theorem 3) state it for the mass action model $\Sigma(\kappa, C)$ of the cycle, with kinetic constants $\kappa$ and conserved totals $C = (E_{tot}, F_{tot}, S_{tot})$ of kinase, phosphatase and substrate: for every $\kappa$ and $C$ the system has at most $2n - 1$ positive steady states; for $n = 2$ this gives at most three. The bound is obtained by reducing the steady-state equations to the positive roots of a single polynomial in one variable.

They also bound the number in regimes of the totals: a [lower bound](at-least-n-1-or-n-steady-states-in-the-n-site-futile-cycle.md) for small enzyme totals and suitable kinetic constants (Theorem 1), and upper bounds in two regimes, [at most $n + 1$ for small enzyme totals](at-most-n-1-steady-states-of-the-futile-cycle-for-small-enzyme-totals.md) (Theorem 4) and [at most one when the enzymes are in excess](at-most-one-steady-state-of-the-futile-cycle-when-enzymes-are-in-excess.md) (Theorem 5), which improve on $2n - 1$ for $n \ge 3$ and for $n \ge 2$ respectively.

## Sources

- L. Wang and E. D. Sontag, On the number of steady states in a multiple futile cycle, J. Math. Biol. 57 (2008), 29–52, Theorems 1, 3, 4 and 5 and equations (6)–(7); theorem and equation numbers as in the arXiv version, arXiv:0704.0036v2, which is titled "A remark on the number of steady states in a multiple futile cycle". <https://arxiv.org/abs/0704.0036>
