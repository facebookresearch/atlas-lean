# Senders competing to persuade and Blackwell-connected environments

A state $\omega \in \Omega$ has a common prior $\mu_0$. A *signal* is a random variable whose distribution may depend on $\omega$; for a set $P$ of signals, $\langle P \rangle$ is the distribution of posterior beliefs of a Bayesian with prior $\mu_0$ who observes all signals in $P$, and $P' \subseteq P$ implies $\langle P \rangle \succeq \langle P' \rangle$, where $\tau \succeq \tau'$ is the Blackwell order (*$\tau$ is more informative than $\tau'$*: $\tau$ is a mean-preserving spread of $\tau'$); $\tau \succ \tau'$ means $\tau \succeq \tau'$ and $\tau \ne \tau'$. There are $n$ senders; sender $i$ chooses a signal $\pi_i$ from a set $\Pi_i$ that contains a null signal $\underline\pi$ with $\langle P \cup \{\underline\pi\} \rangle = \langle P \rangle$ for all $P$; $\Pi = \prod_i \Pi_i$ is the *information environment* and $\Pi_{-i} = \prod_{j \ne i}\Pi_j$. For a profile $\pi$ write $\langle \pi \rangle = \langle \{\pi_1, \dots, \pi_n\} \rangle$, and similarly $\langle \pi_{-i} \rangle$ and $\langle \pi_{-i} \cup \pi_i' \rangle$. Sender $i$'s payoff is $v_i(\langle \pi \rangle)$.

An outcome $\tau$ is *feasible* if $\tau = \langle \pi \rangle$ for some $\pi \in \Pi$; it is an *equilibrium outcome* if $\pi$ can be taken to be a pure-strategy Nash equilibrium; and it is a *collusive outcome* if $\pi$ can be taken to maximize $\sum_i v_i(\langle \pi \rangle)$ over $\Pi$, the collusive outcome being assumed unique. A result holds *regardless of preferences* if it holds for all payoff functions $v_i$ for which the collusive outcome is unique. Each sender has *access to the same set of signals* if $\Pi_i = \Pi_j$ for all $i, j$.

The environment is *Blackwell-connected* if for every $i$, $\pi \in \Pi$ and $\pi_{-i}' \in \Pi_{-i}$ with $\langle \pi \rangle \succeq \langle \pi_{-i}' \rangle$ there is $\pi_i \in \Pi_i$ with $\langle \pi_{-i}' \cup \pi_i \rangle = \langle \pi \rangle$. If it is, then every sender can unilaterally produce every feasible outcome: for each $i$, $\{\langle \pi_i \rangle : \pi_i \in \Pi_i\}$ is the set of feasible outcomes.

## Proof

For the last claim, given a feasible $\langle \pi \rangle$ and a sender $i$, take $\pi_{-i}'$ to consist of null signals, so

$$
\langle \pi_{-i}' \rangle = \langle \emptyset \rangle \preceq \langle \pi \rangle;
$$

Blackwell-connectedness gives $\pi_i$ with

$$
\langle \pi_i \rangle = \langle \pi_{-i}' \cup \pi_i \rangle = \langle \pi \rangle.
$$

## Depends on

None: the page introduces every object it uses.

## Proof depends on

None: the argument is self-contained.

## Sources

- M. Gentzkow and E. Kamenica, "Competition in persuasion", *The Review of Economic Studies* 84(1) (2017), 300–322, <https://doi.org/10.1093/restud/rdw052>: Section 2.1 (the model) and Section 3 (Blackwell-connectedness and Remark 1). The source also assumes that the set of equilibrium outcomes is nonempty and compact.
