# Finite-state Bayesian persuasion problem

A Kamenica–Gentzkow Bayesian persuasion problem models a sender who commits to an arbitrary Blackwell signal experiment about a finite state of nature before a Bayesian receiver observes the signal realization and chooses an optimal action.

A **finite-state Bayesian persuasion problem** consists of:

- a finite nonempty state space $\Omega$ and an interior prior belief $\mu_0 \in \Delta(\Omega)$ (strictly positive on every $\omega \in \Omega$);
- a compact nonempty receiver action space $A$ and continuous utility functions $u : A \times \Omega \to \mathbb{R}$ (receiver) and $v : A \times \Omega \to \mathbb{R}$ (sender);
- a signal realization space $S$ (finite or measurable) and a **signal experiment** $\pi : \Omega \to \Delta(S)$ assigning to each state $\omega$ a distribution $\pi(\cdot \mid \omega)$ over signals.

For each posterior belief $\mu \in \Delta(\Omega)$, define the nonempty compact receiver best-response set and a sender-preferred selection by

$$
A^*(\mu) = \arg\max_{a \in A} \sum_{\omega \in \Omega} \mu(\omega) u(a, \omega), \qquad \hat{a}(\mu) \in \arg\max_{a \in A^*(\mu)} \sum_{\omega \in \Omega} \mu(\omega) v(a, \omega).
$$

The **sender's indirect utility** as a function of the receiver's posterior belief is

$$
\hat{v}(\mu) = \sum_{\omega \in \Omega} \mu(\omega) v\bigl(\hat{a}(\mu), \omega\bigr), \qquad \mu \in \Delta(\Omega),
$$

which is upper semicontinuous on $\Delta(\Omega)$ by Berge's maximum theorem.

## Depends on

- [Expected utility of a lottery](../../choice-and-utility/von-neumann-morgenstern-expected-utility-theorem/expected-utility.md)

## Proof depends on

None.

## Sources

- Emir Kamenica and Matthew Gentzkow, "Bayesian Persuasion", *American Economic Review* 101(6):2590–2615, 2011, [doi:10.1257/aer.101.6.2590](https://doi.org/10.1257/aer.101.6.2590), Section I (pp. 2593–2597).
