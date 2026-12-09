# Selling experiments to a privately informed buyer

A buyer will choose an action `$a_j$` from a nonempty finite set `$A = \{a_1, \dots, a_J\}$` and obtains `$u_{ij}$` if the state is `$\omega_i$`, in a nonempty finite set `$\Omega = \{\omega_1, \dots, \omega_I\}$`. His _type_ is his belief `$\theta \in \Theta = \Delta\Omega$`, distributed according to a Borel probability measure `$F$` on `$\Theta$`. An _experiment_ `$E = (S, \pi)$` is a finite set `$S = \{s_1, \dots, s_K\}$` of signals and probabilities `$\pi_{ik} \ge 0$` with `$\sum_k \pi_{ik} = 1$` for each `$i$`; signal `$s_k$` is drawn with probability `$\pi_{ik}$` in state `$\omega_i$`, independently of the buyer's own information given the state. The _fully informative_ experiment `$\bar E$` has `$K = I$` and `$\pi_{ii} = 1$`. Type `$\theta$`'s value without the experiment is `$u(\theta) = \max_j\sum_i\theta_iu_{ij}$`, and the _value_ of `$E$` to type `$\theta$` is

$$
V(E, \theta) = \sum_{k=1}^K\max_j\sum_{i=1}^I\theta_i\pi_{ik}u_{ij} - u(\theta) \ge 0,
$$

the gain from choosing an action optimally after each signal.

A _mechanism_ assigns to each type `$\theta$` an experiment `$E(\theta)$`, a price `$t(\theta) \ge 0$`, and an action `$\alpha_\theta(s)$` after each signal `$s$` of `$E(\theta)$`, optimal for `$\theta$` given `$s$` whenever `$s$` has positive probability under `$\theta$`, with `$\theta \mapsto t(\theta)$` measurable; it is _incentive compatible_ if

$$
V(E(\theta), \theta) - t(\theta) \ge V(E(\theta'), \theta) - t(\theta')
$$

for all `$\theta, \theta'$`, _individually rational_ if `$V(E(\theta), \theta) - t(\theta) \ge 0$` for all `$\theta$`, and its _revenue_ is the extended nonnegative Lebesgue integral `$\int t\, dF$`, taking values in `$[0,\infty]$`. Its _outcome_ for type `$\theta$` is the joint distribution of the state, the action and the price when the state is drawn from `$\theta$`, the signal from `$E(\theta)$`, and the action is `$\alpha_\theta(s)$`. A mechanism is _responsive_ if each `$E(\theta)$` has signals `$s_1, \dots, s_J$` and `$\alpha_\theta(s_j) = a_j$` for each `$j$`.

A _menu_ is a set `$\mathcal M$` of experiments with prices `$t(E) \ge 0$`; a _choice rule_ for it assigns to each type an element of `$\mathcal M$`, or no purchase, maximizing `$V(E, \theta) - t(E)$` over `$\mathcal M$`, with `$0$` for no purchase, such that the price paid is measurable in `$\theta$`. The menu's _revenue_ is the supremum over its choice rules of the extended nonnegative expected price paid, with the supremum of an empty set of choice-rule revenues taken to be `$0$`, and a menu is _optimal_ if its revenue is maximal among all menus.

## Expansion

Statement prerequisites:

None: the page introduces every object it uses.

Proof prerequisites:

None: the page is a definition.

## Sources

- D. Bergemann, A. Bonatti and A. Smolin, "The design and price of information", *American Economic Review* 108(1) (2018), 1–49, <https://doi.org/10.1257/aer.20161079>: Section I (the model), Section II.A (the value of information (6)) and Section II.B (the seller's problem (8)–(9), responsive experiments (10) and outcomes).
