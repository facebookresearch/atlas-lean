# Selling experiments to a privately informed buyer

A buyer will choose an action $a_j$ from a finite set $A = \{a_1, \dots, a_J\}$ and obtains $u_{ij}$ if the state is $\omega_i$, in a finite set $\Omega = \{\omega_1, \dots, \omega_I\}$. His *type* is his belief $\theta \in \Theta = \Delta\Omega$, distributed according to a Borel probability measure $F$ on $\Theta$. An *experiment* $E = (S, \pi)$ is a finite set $S = \{s_1, \dots, s_K\}$ of signals and probabilities $\pi_{ik} \ge 0$ with $\sum_k \pi_{ik} = 1$ for each $i$; signal $s_k$ is drawn with probability $\pi_{ik}$ in state $\omega_i$, independently of the buyer's own information given the state. The *fully informative* experiment $\bar E$ has $K = I$ and $\pi_{ii} = 1$. Type $\theta$'s value without the experiment is $u(\theta) = \max_j\sum_i\theta_iu_{ij}$, and the *value* of $E$ to type $\theta$ is

$$
V(E, \theta) = \sum_{k=1}^K\max_j\sum_{i=1}^I\theta_i\pi_{ik}u_{ij} - u(\theta) \ge 0,
$$

the gain from choosing an action optimally after each signal.

A *mechanism* assigns to each type $\theta$ an experiment $E(\theta)$, a price $t(\theta) \ge 0$, and an action $\alpha_\theta(s)$ after each signal $s$ of $E(\theta)$, optimal for $\theta$ given $s$ whenever $s$ has positive probability under $\theta$, with $\theta \mapsto t(\theta)$ measurable; it is *incentive compatible* if

$$
V(E(\theta), \theta) - t(\theta) \ge V(E(\theta'), \theta) - t(\theta')
$$

for all $\theta, \theta'$, *individually rational* if $V(E(\theta), \theta) - t(\theta) \ge 0$ for all $\theta$, and its *revenue* is $\int t\, dF$. Its *outcome* for type $\theta$ is the joint distribution of the state, the action and the price when the state is drawn from $\theta$, the signal from $E(\theta)$, and the action is $\alpha_\theta(s)$. A mechanism is *responsive* if each $E(\theta)$ has signals $s_1, \dots, s_J$ and $\alpha_\theta(s_j) = a_j$ for each $j$.

A *menu* is a set $\mathcal M$ of experiments with prices $t(E) \ge 0$; a *choice rule* for it assigns to each type an element of $\mathcal M$, or no purchase, maximizing $V(E, \theta) - t(E)$ over $\mathcal M$, with $0$ for no purchase, such that the price paid is measurable in $\theta$. The menu's *revenue* is the supremum over its choice rules of the expected price paid, and a menu is *optimal* if its revenue is maximal among all menus.

## Depends on

None: the page introduces every object it uses.

## Proof depends on

None: the page is a definition.

## Sources

- D. Bergemann, A. Bonatti and A. Smolin, "The design and price of information", *American Economic Review* 108(1) (2018), 1–49, <https://doi.org/10.1257/aer.20161079>: Section I (the model), Section II.A (the value of information (6)) and Section II.B (the seller's problem (8)–(9), responsive experiments (10) and outcomes).
