# Payoffs and equilibrium in the political game

This page makes precise the histories, strategies, payoffs and equilibrium notion of the game in
[sustainable mechanisms with a self-interested politician](../dynamic-mirrlees-taxation-under-political-economy/sustainable-mechanisms-with-a-self-interested-politician.md).

- *Actions and public histories.* The politician's action at date $t$ is

    $$\upsilon_t = (\tilde M_t, \xi_t, \tilde x_t, \tilde x'_t, \tilde c'_t),$$

    with
    $\tilde M_t \in \mathcal M_t$, $\xi_t \in \{0, 1\}$, $\tilde x_t, \tilde x'_t \in [0, F(K_t, L_t)]$ and $\tilde c'_t \ge 0$ a consumption function of report histories. The
    public history up to date $t$ is

    $$h^t = (K_0, \iota_0, \upsilon_0, \rho_0, K_1, \dots, K_t, \iota_t, \upsilon_t, \rho_t, K_{t+1}).$$

- *Strategies.* The politician in power at date $t$ chooses $\upsilon_t$ as a function of $h^{t-1}$ and of the profile of all past reports;
  citizen $i$ chooses the message $z^i_t \in Z_t$ as a function of his type history $\theta^{i,t}$, his past messages $z^{i,t-1}$, $h^{t-1}$ and the submechanism $\tilde M_t$ offered at stage 1 of date $t$;
  the electoral decision $\rho_t \in \{0, 1\}$ is a function of $h^{t-1}$ and $\upsilon_t$, taken by a randomly chosen citizen.
- *Payoffs.* Citizen $i$ receives $\sum_{t \ge 0} \beta^t u(c^i_t, l^i_t \mid \theta^i_t)$, where $l^i_t = \tilde l_t(z^{i,t})$ and $c^i_t$ is $\tilde c_t(z^{i,t})$ if
  $\xi_t = 0$ and $\tilde c'_t(z^{i,t})$ if $\xi_t = 1$, evaluated in expectation over his own type process. The politician in power at date $t$
  receives $v(r_s)$ at each date $s \ge t$ at which he still holds office, with $r_s = \tilde x_s$ if $\xi_s = 0$ and $r_s = \tilde x'_s$ if $\xi_s = 1$,
  discounted by $\delta^{s - t}$, and nothing once he is replaced; a replaced politician never returns to office.
- *Equilibrium.* An *equilibrium* is a profile of these strategies with a belief system (each player's beliefs about the citizens' type
  histories at each of his information sets) such that, at every information set, each player's continuation strategy maximizes his
  expected continuation payoff given the others' strategies and his beliefs, and beliefs are derived by Bayes' rule wherever possible.
- *Equilibrium path.* Since there is no aggregate uncertainty, strategies determine a single public history $\bar h^t$ for each $t$, the
  *equilibrium path*; a public history not of this form is *off the path*. A citizen's single report does not change aggregate labour, so
  it does not move the public history off the path.

## Depends on

- [Sustainable mechanisms with a self-interested politician](../dynamic-mirrlees-taxation-under-political-economy/sustainable-mechanisms-with-a-self-interested-politician.md)

## Proof depends on

None: a definition has no proof.

## Sources

- Daron Acemoglu, Mikhail Golosov and Aleh Tsyvinski, "Dynamic Mirrlees Taxation under Political Economy Constraints", *The Review of Economic Studies* 77(3) (volume dated 2010; first published online December 2009), 841–881, <https://doi.org/10.1111/j.1467-937X.2009.00587.x>, Section 2.3 (the timing of period $t$ and the electoral decision by a randomly chosen citizen), Section 2.4 (actions,
  public histories and strategies) and Section 2.5 (Definition 1, the perfect Bayesian equilibrium). The payoffs, the rule that a replaced
  politician never returns to office, and the single equilibrium path are stated here from the source's description of politicians and
  citizens and its assumption of no aggregate uncertainty. Citizens' date-$t$ strategies are allowed to depend on the stage-1 offer $\tilde M_t$, matching the period-$t$ timing of Section 2.3 (the source's notation in Section 2.4 writes $\alpha^i_t$ on $Z^{t-1} \times H^{t-1} \times \Theta^t$).
