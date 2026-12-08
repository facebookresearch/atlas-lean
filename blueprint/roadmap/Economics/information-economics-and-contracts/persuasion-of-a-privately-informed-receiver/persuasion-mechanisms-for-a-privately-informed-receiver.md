# Persuasion mechanisms for a privately informed receiver

A state $\omega \in [0, 1]$ has distribution function $F$ with $\mathbb{E}[\omega] \in (0, 1)$, and the Receiver has a private type $r \in [0, 1]$, independent of $\omega$, with distribution function $G$. The Receiver chooses $a \in \{0, 1\}$, and the Receiver's and the Sender's utilities are

$$
u(\omega, r, a) = a\,(\omega - r), \qquad v(\omega, r, a) = a + \rho(r)\, u(\omega, r, a),
$$

where $\rho : [0, 1] \to \mathbb{R}$ is bounded and measurable.

A *persuasion mechanism* is a measurable $\pi : [0, 1] \times [0, 1] \to [0, 1]$: the Receiver reports a type $\hat r$, and in state $\omega$ the mechanism recommends acting with probability $\pi(\omega, \hat r)$ and not acting otherwise. A Receiver of type $r$ who reports $\hat r$ and takes action $a_0$ after the recommendation not to act and $a_1$ after the recommendation to act gets

$$
U_\pi(r, \hat r, a_0, a_1) = \int \big( a_0 (1 - \pi(\omega, \hat r)) + a_1 \pi(\omega, \hat r) \big)(\omega - r)\, dF(\omega) .
$$

Write $U_\pi(r) = U_\pi(r, r, 0, 1)$, $q_\pi(\hat r) = \int \pi(\omega, \hat r)\, dF(\omega)$ and $p_\pi(\hat r) = \int \omega\, \pi(\omega, \hat r)\, dF(\omega)$, so that $U_\pi(r, \hat r, 0, 1) = p_\pi(\hat r) - q_\pi(\hat r)\, r$. The mechanism is *incentive compatible* if $U_\pi(r) \ge U_\pi(r, \hat r, a_0, a_1)$ for all $r, \hat r \in [0, 1]$ and $a_0, a_1 \in \{0, 1\}$; then $U_\pi$ is the Receiver's *interim utility* and $q_\pi$ his *interim action*. A pair $(U, q)$ is *implementable* if $U = U_\pi$ and $q = q_\pi$ for some incentive-compatible $\pi$.

An *experiment* is a family $\mu(\cdot \mid \omega)$ of distribution functions of a message $m \in [0, 1]$; it is *direct* if $\mathbb{E}[\omega \mid m] = m$. A persuasion mechanism $\pi$ is *equivalent to an experiment* if there is a direct experiment $\mu$ with

$$
1 - \mu(r \mid \omega) \le \pi(\omega, r) \le 1 - \mu(r^- \mid \omega)
$$

for all $\omega$ and $r$, where $\mu(r^- \mid \omega)$ is the left limit; $(U, q)$ is *implementable by an experiment* if this holds for some incentive-compatible $\pi$ implementing it.

The *full-disclosure* and *no-disclosure* interim utilities are $\bar U(r) = \int_r^1 (\omega - r)\, dF(\omega)$ and $\underline U(r) = \max\{\mathbb{E}[\omega] - r, 0\}$.

## Depends on

None: the definition introduces every object it uses.

## Proof depends on

None: a definition has no proof.

## Sources

- A. Kolotilin, T. Mylovanov, A. Zapechelnyuk and M. Li, "Persuasion of a privately informed receiver", *Econometrica* 85(6) (2017), 1949–1964, <https://doi.org/10.3982/ECTA13251>: Sections 2.1–2.3 (the setup, utilities (1), persuasion mechanisms and incentive compatibility (2), experiments, direct experiments and equivalence (6)) and Section 3.1 (the bounds). Read in the published version.
