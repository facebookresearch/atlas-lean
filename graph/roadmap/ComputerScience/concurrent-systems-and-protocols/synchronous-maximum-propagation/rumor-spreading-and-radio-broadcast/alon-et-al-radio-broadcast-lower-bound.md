# Alon–Bar-Noy–Linial–Peleg: radio broadcast needs Ω(log² n) rounds on radius-2 networks

There are radio networks of radius $2$ from the source in which every broadcast schedule, even one designed centrally with full knowledge of the network, needs $\Omega(\log^2 n)$ rounds, matching the $O(\log^2 n)$ upper bound for radius-$2$ networks.

**Theorem (Alon, Bar-Noy, Linial and Peleg, 1991).** A *radio network* is an undirected graph whose vertices are processors acting in synchronous steps; in each step a processor either transmits or keeps silent, and it receives a message in that step if and only if it is silent and exactly one of its neighbours transmits. A *broadcast schedule* for a source $s$ is a list $(T_1, \dots, T_t)$ of sets of processors; in step $i$ every processor of $T_i$ that already holds the message $M$ transmits it, and the schedule is a broadcast schedule if afterwards every processor holds $M$. For families $\mathcal{H}$ and $\mathcal{F}$ of nonempty subsets of $N = \{1, \dots, n\}$, say that $F$ *hits* $H$ if $|F \cap H| = 1$, and let $t(\mathcal{H})$ be the least $|\mathcal{F}|$ such that every $H \in \mathcal{H}$ is hit by some $F \in \mathcal{F}$; let $t(n) = \max t(\mathcal{H})$ over all families $\mathcal{H}$ of $n$ subsets of $N$. Then there are positive constants $c_1, c_2$ such that

$$
c_1 \log^2 n \le t(n) \le c_2 \log^2 n \quad \text{for all } n \ge 2 .
$$

The lower bound remains true, with a smaller constant, for families of polynomially many nonempty subsets of an $m$-element ground set: there are a constant $c > 0$ and, for every $m \ge 2$, a family $\mathcal H_m$ of at most $m^8$ nonempty subsets of $\{1, \dots, m\}$ (repeated sets being discarded) with $t(\mathcal H_m) \ge c \log^2 m$. Consequently, for the radius-$2$ network $G_m$ consisting of a source $s$, a layer $V_1 = \{1, \dots, m\}$ of neighbours of $s$, and one vertex of a layer $V_2$ for each $H \in \mathcal H_m$ adjacent exactly to the elements of $H$, with no edges inside $V_1$ or $V_2$, every broadcast schedule requires at least $c \log^2 m$ rounds; since $G_m$ has order $N = 1 + m + |\mathcal H_m| \le 2m^8$, we have $\log N = \Theta(\log m)$, so this is $\Omega(\log^2 N)$ in terms of the order $N$ of the network.

## Expansion

In the network $G_m$, after the first step (the source transmits) all of $V_1$ holds the message. A vertex of $V_2$ receives the message in a step exactly when exactly one of its neighbours, all of which lie in $V_1$, transmits; transmissions by the source or by already informed vertices of $V_2$ cannot help, because the source has no neighbour in $V_2$ and $V_2$ is independent, so they can only add collisions at vertices of $V_1$, which are already informed. Identifying each vertex of $V_2$ with its neighbourhood $H \subseteq V_1$ therefore turns broadcast scheduling into the hitting problem defining $t(\cdot)$, where $F$ is the set of transmitting vertices of $V_1$ in a step; every set $H$ must be nonempty, since a vertex of $V_2$ with no neighbour could never be informed. The upper bound $t(n) = O(\log^2 n)$ was established earlier by Bar-Yehuda, Goldreich and Itai. The lower bound is probabilistic: $\mathcal H_m$ is the union of about $0.2 \log m$ subfamilies $\mathcal{H}_l$, $0.4 \log m < l < 0.6 \log m$, each consisting of $m^7$ random sets that contain every element independently with probability $2^{-l}$; empty or repeated samples are discarded, which, since an empty sample has probability at most $(1 - m^{-0.6})^m \le e^{-m^{0.4}}$, changes the argument only by a negligible tail term. A transmission set $F$ hits a set of $\mathcal{H}_l$ with constant probability only if $|F|$ is close to $2^l$, so each $\mathcal{H}_l$ needs about $\log m$ transmission sets of its own size. A pigeonhole lemma finds, for every fixed family $\mathcal{F}$ of fewer than $(\log^2 m)/100$ sets, an index $l$ and a subfamily of $\mathcal{F}$ whose union is small while the other sets stay large after removing it; the Harris (FKG) inequality for increasing events then shows that a random set of $\mathcal{H}_l$ is hit by no set of $\mathcal{F}$ with probability at least an inverse polynomial in $m$, so all $m^7$ independent samples are hit only with probability $\exp(-m^{\Omega(1)})$, and a union bound over the at most $2^{m \log^2 m}$ families $\mathcal F$ shows that some outcome of the sampling has no hitting family of fewer than $(\log^2 m)/100$ sets.

Key unstated prerequisites needed before this node is ready for formalization:

- The radio network model and broadcast schedules as defined above, including that a transmitting processor receives nothing in that step.
- The reduction of broadcast schedules on layered radius-$2$ graphs to the hitting problem for set families.
- The probabilistic method with union bounds over all candidate families $\mathcal{F}$, and the pigeonhole lemma selecting the index $l$, for the lower bound.
- The $O(\log^2 n)$ hitting families for the upper bound.

## Depends on

None.

## Proof depends on

- [Harris inequality](../../../../Probability/correlation-inequalities/harris-fkg-bk/harris-inequality/harris-inequality.md)

## Sources

- Noga Alon, Amotz Bar-Noy, Nathan Linial and David Peleg, "A lower bound for radio broadcast", Journal of Computer and System Sciences 43(2) (1991), 290–298, [https://doi.org/10.1016/0022-0000(91)90015-w](https://doi.org/10.1016/0022-0000%2891%2990015-w) (Theorem 2.1 and Corollary 2.1; model in Section 1, reduction in Section 2).
