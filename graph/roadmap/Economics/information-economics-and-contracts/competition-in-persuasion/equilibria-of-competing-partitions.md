# Equilibria of competing partitions

In [competition in persuasion](senders-competing-to-persuade-and-blackwell-connected-environments.md), let $\Omega$ be finite with $\mu_0$ of full support, $n \ge 2$, and let every sender choose an arbitrary partition of $\Omega$, observing a signal meaning learning the cell of the partition containing $\omega$. Suppose senders have *simple persuasion preferences*: $v_i(\tau) = \sum_{E \in \rho_\tau}\mu_0(E)\tilde v_i(E)$ for some $\tilde v_i$, where $\rho_\tau$ is a partition inducing $\tau$. Call an event $E$ *unimprovable* for sender $i$ if $\tilde v_i(E) \ge \sum_{E' \in \rho'}\mu_0(E')\tilde v_i(E')/\mu_0(E)$ for every partition $\rho'$ of $E$. Then the outcome of a partition $\rho$ is an equilibrium outcome if and only if every event in $\rho$ is unimprovable for every sender.

## Depends on

- [Equilibrium outcomes are the outcomes no sender wants to improve](equilibrium-outcomes-are-the-outcomes-no-sender-wants-to-improve.md)

## Proof depends on

None.

## Sources

- M. Gentzkow and E. Kamenica, "Competition in persuasion", *The Review of Economic Studies* 84(1) (2017), 300–322, <https://doi.org/10.1093/restud/rdw052>: Section 5.2, Proposition 3. This page states the characterization for equilibrium outcomes. The source's proof applies Proposition 2 and uses that the outcome of one partition is more informative than that of another only if it refines it.
