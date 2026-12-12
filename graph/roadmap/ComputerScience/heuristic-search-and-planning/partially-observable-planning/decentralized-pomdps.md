# Decentralized POMDPs

A *decentralized POMDP* (Dec-POMDP) models a team of $n \ge 1$ agents that act on a common environment and are
rewarded together, each agent acting on its own observations only. It consists of:

- a finite set $S$ of states;
- for each agent $i \in \{1, \dots, n\}$, a finite set $A_i$ of actions and a finite set $O_i$ of observations;
  the joint actions are $A = A_1 \times \dots \times A_n$ and the joint observations $O = O_1 \times \dots \times O_n$;
- transition probabilities $T(s' \mid s, a)$, a probability distribution $T(\cdot \mid s, a)$ on $S$ for each
  state $s$ and joint action $a$;
- observation probabilities $Z(o \mid a, s')$, a probability distribution $Z(\cdot \mid a, s')$ on $O$ for each
  joint action $a$ and state $s'$;
- a reward function $R : S \times A \to \mathbb{R}$, shared by all agents;
- an initial state distribution $b_0$ on $S$.

With one agent these are the data of a [finite POMDP](finite-pomdps.md).

**Dynamics.** Fix a horizon $h \ge 1$. The initial state $s_0$ is drawn from $b_0$. At each stage
$t = 0, \dots, h - 1$, every agent $i$ chooses an action $a_{i,t} \in A_i$, forming the joint action
$a_t = (a_{1,t}, \dots, a_{n,t})$, and the team receives the reward $R(s_t, a_t)$. The next state $s_{t+1}$ is
drawn from $T(\cdot \mid s_t, a_t)$, and then a joint observation $o_{t+1} = (o_{1,t+1}, \dots, o_{n,t+1})$ is
drawn from $Z(\cdot \mid a_t, s_{t+1})$, of which agent $i$ receives only its own component $o_{i,t+1}$. The agents
observe neither the state, nor the actions and observations of the other agents, nor the rewards, and they do
not communicate except through the environment.

**Policies.** The *observation history* of agent $i$ at stage $t$ is $\bar o_{i,t} = (o_{i,1}, \dots, o_{i,t})$,
the empty sequence at $t = 0$. For horizon $h$, a (deterministic) *local policy* $\pi_i$ of agent $i$ maps each
sequence over $O_i$ of length at most $h - 1$ to an action in $A_i$, and agent $i$ takes the action
$a_{i,t} = \pi_i(\bar o_{i,t})$ at stage $t$. Such a policy is written out explicitly as a *policy tree* with $h$
levels: its nodes are these sequences, the root is the empty sequence, each sequence $\bar o_i$ of length less than
$h - 1$ has the children $\bar o_i\, o$ for $o \in O_i$ (the edge to $\bar o_i\, o$ labeled $o$), and each node is
labeled with the action $\pi_i$ assigns to it. A *joint policy* is a tuple $\pi = (\pi_1, \dots, \pi_n)$ of local
policies. On a joint observation history $\bar o_t = (\bar o_{1,t}, \dots, \bar o_{n,t})$ it prescribes the joint
action $\pi(\bar o_t) = (\pi_1(\bar o_{1,t}), \dots, \pi_n(\bar o_{n,t}))$; each agent's action depends only on
its own history.

## Depends on

- [Finite POMDPs](finite-pomdps.md)

## Sources

- F. A. Oliehoek and C. Amato, *A Concise Introduction to Decentralized POMDPs*, SpringerBriefs in Intelligent Systems, Springer, 2016, doi:[10.1007/978-3-319-28929-8](https://doi.org/10.1007/978-3-319-28929-8). Numbering of the version read, the authors' pre-print at <https://www.fransoliehoek.net/docs/OliehoekAmato16book.pdf> (title page "Author version, July 6, 2015"), which lacks the corrections of the copy-editing phase; the copy at <https://www.ccs.neu.edu/home/camato/publications/OliehoekAmato16book.pdf>, dated April 21, 2016 on its title page, has the same text: Section 2.2 with Definition 2 (the Dec-POMDP tuple, with the horizon $h$ as one of its entries, joint actions and observations, $\Pr(s' \mid s, a)$ and $\Pr(o \mid a, s')$, $R : S \times A \to \mathbb{R}$, $b_0$, agents observing only their own components and not the rewards, no communication), Section 3.2 with Definitions 15 and 17 (observation histories $\bar o_{i,t} = (o_{i,1}, \dots, o_{i,t})$, deterministic policies $\pi_i : \bar O_i \to A_i$ and the induced joint action $\pi(\bar o)$), and Figure 3.1 with the text before it (a deterministic policy represented as a policy tree).
- D. S. Bernstein, R. Givan, N. Immerman and S. Zilberstein, "The complexity of decentralized control of Markov decision processes", *Mathematics of Operations Research* 27(4) (2002) 819–840, doi:[10.1287/moor.27.4.819.297](https://doi.org/10.1287/moor.27.4.819.297). Numbering of the version read, the authors' copy at <http://www.cs.umass.edu/~immerman/pub/bgiz.pdf>: Section 4, the DEC-POMDP tuple (finite action and observation sets, written out for two agents), local policies as maps from an agent's own observation histories to its actions, and joint policies. That model is more general in its reward $R(s, a, s')$ and its observation probabilities, which may also depend on the previous state $s$, starts from a distinguished initial state, and includes in the tuple a horizon $T < |S|$ and a threshold for its decision problem.
