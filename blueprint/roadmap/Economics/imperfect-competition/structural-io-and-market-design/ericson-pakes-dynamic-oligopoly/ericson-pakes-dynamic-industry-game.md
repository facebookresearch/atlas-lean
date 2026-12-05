# Ericson–Pakes dynamic oligopoly industry game

The Ericson–Pakes–Doraszelski–Satterthwaite framework models an infinite-horizon discrete-time dynamic oligopoly in which heterogeneous firms compete in static product markets while making Markovian investment, entry, and exit decisions under private shocks and stochastic state transitions.

An **Ericson–Pakes dynamic industry game** (with Doraszelski–Satterthwaite private shocks) consists of:

- a finite firm-level quality/productivity state space $\Omega = \{1, \dots, \bar{\omega}\}$ and maximum active-firm count $\bar{N} \ge 1$, giving a finite **industry state** $s \in \mathcal{S} \subset \mathbb{N}^{\bar{\omega}}$ with $\sum_{\omega} s_\omega \le \bar{N}$ counting active firms in each state, and rival-state space $\mathcal{S}_{-1} \subset \mathbb{N}^{\bar{\omega}}$ with $\sum_{\omega} (s_{-i})_\omega \le \bar{N} - 1$;
- a bounded static single-period profit function $\pi : \Omega \times \mathcal{S} \to \mathbb{R}$;
- a common discount factor $\beta \in (0, 1)$, incumbent investment choices $x \in [0, \bar{x}]$ with strictly increasing, strictly convex $C^1$ investment cost $c(x)$ ($c(0) = 0$, $c' > 0$), i.i.d. private incumbent exit scrap values $\phi$ drawn from a continuous bounded-support CDF $F_\phi$, and one short-lived potential entrant per vacant slot ($\bar{N} - \sum_\omega s_\omega$ potential entrants deciding simultaneously), each drawing an i.i.d. private setup cost $\kappa$ from a continuous bounded-support CDF $F_\kappa$ with fixed entry state $\omega^e \in \Omega$;
- firm-level Markov transition probabilities $P(\omega' \mid \omega, x)$ continuous in $x$, which together with a Markov strategy profile $\sigma = (x, p^{\mathrm{stay}}, p^{\mathrm{ent}})$ induce the finite-state **industry transition matrix** $Q(s' \mid s, \sigma) = \mathbb{P}(s_{t+1} = s' \mid s_t = s)$ on $\mathcal{S}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Ulrich Doraszelski and Mark Satterthwaite, "Computable Markov-perfect industry dynamics", *The RAND Journal of Economics* 41(2):215–243, 2010, [doi:10.1111/j.1756-2171.2010.00097.x](https://doi.org/10.1111/j.1756-2171.2010.00097.x), Section 2 (pp. 217–222).
- Richard Ericson and Ariel Pakes, "Markov-Perfect Industry Dynamics: A Framework for Empirical Work", *The Review of Economic Studies* 62(1):53–82, 1995, [doi:10.2307/2297841](https://doi.org/10.2307/2297841), Sections II.A–II.C (pp. 55–61).
