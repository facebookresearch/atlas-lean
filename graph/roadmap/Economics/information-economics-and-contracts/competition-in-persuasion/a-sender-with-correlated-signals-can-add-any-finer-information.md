# A sender with correlated signals can add any finer information

Let $\Omega$ be finite with a prior $\mu_0$ of full support, and let $u$ be uniformly distributed on $[0, 1]$, independent of $\omega$. A *correlated signal* is a finite partition of $\Omega \times [0, 1]$ whose cells are finite unions of sets $\{\omega\} \times I$ with $I \subseteq [0, 1]$ an interval; observing it means learning the cell that contains $(\omega, u)$. For a finite set $P$ of correlated signals, $\langle P \rangle$ is the distribution of the posterior belief about $\omega$ given the cell of the common refinement of $P$. Write $\tau \succeq \tau'$ if $\tau$ is a mean-preserving spread of $\tau'$: there is a Markov kernel $K$ on $\Delta(\Omega)$ such that each $K(\mu, \cdot)$ has barycenter $\mu$ and $\tau = \int K(\mu, \cdot)\, d\tau'(\mu)$. Then:

1. for every finite set $P$ of correlated signals and every finitely supported $\tau \succeq \langle P \rangle$ there is a correlated signal $\pi'$ with $\langle P \cup \{\pi'\} \rangle = \tau$;
2. consequently, in [competition in persuasion](senders-competing-to-persuade-and-blackwell-connected-environments.md) with every $\Pi_i$ equal to the set of correlated signals, every sender has access to the same set of signals and the environment is Blackwell-connected.

## Proof

Let $C$ be a cell of the common refinement of $P$ with $\Pr(C) > 0$. For each $\omega$, $C \cap (\{\omega\} \times [0, 1]) = \{\omega\} \times U_{C, \omega}$ with $U_{C, \omega}$ a finite union of intervals of total length $\ell_{C, \omega}$, so $\Pr(C) = \sum_\omega \mu_0(\omega)\ell_{C, \omega}$ and the posterior is $\mu_C(\omega) = \mu_0(\omega)\ell_{C, \omega}/\Pr(C)$. As $\tau$ has finite support, $K(\mu_C, \cdot) = \sum_\nu \kappa_{C, \nu}\delta_\nu$ for finitely many $\nu$ with $\sum_\nu \kappa_{C, \nu}\nu = \mu_C$. Where $\mu_C(\omega) = 0$, full support gives $\ell_{C, \omega} = 0$ and every such $\nu$ has $\nu(\omega) = 0$; where $\mu_C(\omega) > 0$, cut $U_{C, \omega}$ into finite unions of intervals $U_{C, \omega, \nu}$ of lengths $\kappa_{C, \nu}\nu(\omega)\ell_{C, \omega}/\mu_C(\omega)$, which add up to $\ell_{C, \omega}$. The sets $C_\nu = \bigcup_\omega \{\omega\} \times U_{C, \omega, \nu}$, over all cells $C$ and their $\nu$, together with the null cells of the refinement, form a correlated signal $\pi'$ whose common refinement with $P$ consists of the $C_\nu$. Since $\mu_0(\omega)\ell_{C, \omega}/\mu_C(\omega) = \Pr(C)$, $\Pr(C_\nu) = \kappa_{C, \nu}\Pr(C)$ and the posterior given $C_\nu$ is $\nu$, so

$$
\langle P \cup \{\pi'\} \rangle = \sum_C \Pr(C)\sum_\nu \kappa_{C, \nu}\delta_\nu = \tau.
$$

For 2, outcomes of profiles of correlated signals have finite support, so 1 applied to $P = \{\pi_j : j \ne i\}$ is Blackwell-connectedness.

## Depends on

- [Senders competing to persuade and Blackwell-connected environments](senders-competing-to-persuade-and-blackwell-connected-environments.md)

## Proof depends on

None: the argument is self-contained.

## Sources

- M. Gentzkow and E. Kamenica, "Competition in persuasion", *The Review of Economic Studies* 84(1) (2017), 300–322, <https://doi.org/10.1093/restud/rdw052>: Section 2.3, where the source contrasts its environments with one in which each sender can conduct any experiment, including experiments arbitrarily correlated with those of other senders, and P. Dworczak and G. Martini, "The simple economics of optimal persuasion", authors' version of March 14, 2018, Section 7.1, which adopts competition in persuasion with arbitrarily correlated signals for a state $X \in [0, 1]$. This page fixes the formalization above for a finite state.
