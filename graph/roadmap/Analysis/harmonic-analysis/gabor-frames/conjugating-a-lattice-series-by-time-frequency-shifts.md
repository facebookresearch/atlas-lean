# Conjugating a lattice series of time-frequency shifts gives an operator-valued Fourier series

Let $d\ge1$, let $\Lambda=L\mathbb Z^{2d}$ with $L\in\mathrm{GL}_{2d}(\mathbb R)$ be a full-rank lattice, and let $\pi(z)$, $z\in\mathbb R^{2d}$, be the [time-frequency shifts](../time-frequency-representations/time-frequency-shift-operators.md) on $L^2(\mathbb R^d)$. For $a\in\ell^1(\Lambda)$ put $\pi(a)=\sum_{\lambda\in\Lambda}a_\lambda\pi(\lambda)$, a series that converges absolutely in the operator norm. Let $J(x,\omega)=(\omega,-x)$ on $\mathbb R^{2d}$, and let $\tau(z)=L^TJz$, a linear bijection of $\mathbb R^{2d}$.

For a family $B=(B_k)_{k\in\mathbb Z^{2d}}$ of bounded operators on $L^2(\mathbb R^d)$ with $\sum_k\|B_k\|<\infty$ put

$$
G_B(t)=\sum_{k\in\mathbb Z^{2d}}B_k\,e^{2\pi i\langle k,t\rangle}\qquad(t\in\mathbb R^{2d}).
$$

1. Let $a\in\ell^1(\Lambda)$ and $B_k=a_{Lk}\,\pi(Lk)$. Then $G_B(\tau(z))=\pi(z)\,\pi(a)\,\pi(z)^*$ for every $z\in\mathbb R^{2d}$.
2. For every family $B$ as above, $B_k=\int_{[0,1]^{2d}}G_B(t)\,e^{-2\pi i\langle k,t\rangle}\,dt$ for every $k$, a [Bochner integral](../../../MeasureTheory/integration/bochner-integration-and-integrability/the-bochner-integral-via-l/README.md) of a continuous function with values in the bounded operators with the operator norm. So the function $G_B$ determines $B$, and $a\in\ell^1(\Lambda)$ is determined by the operator $\pi(a)$.
3. If $G_B(\tau(z))=\pi(z)\,G_B(0)\,\pi(z)^*$ for every $z\in\mathbb R^{2d}$, then there is a unique $b\in\ell^1(\Lambda)$ with $B_k=b_{Lk}\,\pi(Lk)$ for every $k$, and $G_B(0)=\pi(b)$.

## Depends on

- [Translation, modulation, and time-frequency shift operators](../time-frequency-representations/time-frequency-shift-operators.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Heisenberg commutation relations and Fourier intertwining](../time-frequency-representations/heisenberg-commutation-relations.md)
- [Bounded operators that commute with all time-frequency shifts are scalar](../time-frequency-representations/operators-commuting-with-all-time-frequency-shifts.md), for item 3
- [Passing a continuous linear map through a Bochner integral](../../../MeasureTheory/integration/bochner-integration-and-integrability/continuous-linear-maps-commute-with-integration/passing-a-continuous-linear-map-through-a-bochne.md), for the conjugation of the coefficients in item 3

## Expansion

- Source check: compare the operator-valued series with the proof of Wiener's lemma in the article cited below.

## Sources

- K. Gröchenig and M. Leinert, *Wiener's lemma for twisted convolution and Gabor frames*, J. Amer. Math. Soc. 17 (2004), 1–18, <https://doi.org/10.1090/S0894-0347-03-00444-2> (not read; unverified), as background. The statement in this form and its proof are derived here.
