# Hawkes-Jalali-Colquhoun exact distributions with missed brief events

When single-channel events shorter than a resolution $\tau$ go undetected, the apparent open-time density of a Markov gating model is given exactly by a matrix formula for apparent openings up to $3\tau$, and by an accurate exponential asymptotic form beyond.

Let a channel gate as in the ideal theory with generator blocks $Q_{\mathcal{AA}},Q_{\mathcal{AF}},Q_{\mathcal{FA}},Q_{\mathcal{FF}}$, and suppose every sojourn shorter than a resolution $\tau>0$ is undetected while every longer one is detected, so that an apparent opening is a detected open sojourn together with subsequent undetected brief shuttings and openings. Let $\phi_{\mathcal A}$ be the stationary distribution of the open state entered at the start of an apparent opening, the left Perron vector of the source's transition matrix between successive apparent openings.

**Theorem (Hawkes, Jalali and Colquhoun, 1990).** Under the hypotheses above the apparent open-time density vanishes on $(0,\tau)$ and, for $t\ge\tau$,

$$
f_{\mathrm{app}}(t)=\phi_{\mathcal A}\,{}^{\mathcal A}R(t-\tau)\,Q_{\mathcal{AF}}\,e^{Q_{\mathcal{FF}}\tau}u_{\mathcal F},
$$

where ${}^{\mathcal A}R$ solves a matrix renewal equation whose exact solution on $[0,2\tau]$ gives $f_{\mathrm{app}}$ exactly for $t\le3\tau$; for larger $t$, ${}^{\mathcal A}R$ is approximated asymptotically by a sum of $k_A$ exponentials whose rates are roots of an explicit determinant equation, with coefficients not necessarily positive.

## Depends on

None.

## Proof depends on

- [Colquhoun-Hawkes theorem on single-channel dwell-time distributions](colquhoun-hawkes-single-channel-dwell-times.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Apparent open and shut intervals when sojourns shorter than the resolution are undetected, and the stationary distribution of the state entered at the start of an apparent opening
2. Matrix renewal equation for the open-class reliability function with dead time and its exact solution on [0, 2 tau]
3. Exact apparent open-time density for t in [tau, 3 tau] and the asymptotic exponential approximation for larger times

## Sources

- [A. G. Hawkes, A. Jalali and D. Colquhoun, *The distributions of the apparent open times and shut times in a single channel record when brief events cannot be detected*, Phil. Trans. R. Soc. Lond. A 332 (1990), 511-538](https://doi.org/10.1098/rsta.1990.0129)
