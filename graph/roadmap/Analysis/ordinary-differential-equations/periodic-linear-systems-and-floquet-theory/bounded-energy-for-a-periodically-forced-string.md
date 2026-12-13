# Bounded energy and periodic response for a periodically forced Dirichlet string

The infinite-dimensional period map of a Dirichlet string acts mode by mode, but boundedness of the full energy requires a summability condition across modes. Fix $L,c,P>0$ and let $F$ be a real $P$-periodic forcing in $L^2((0,P)\times(0,L))$ over one period. Consider $u_{tt}=c^2u_{xx}+F$ with zero displacement at both ends, in the finite-energy state space $H_0^1(0,L)\times L^2(0,L)$. Let $F_n$ denote the coefficients in $e_n(x)=\sqrt{2/L}\sin(n\pi x/L)$. Write

$$
 \omega_n=cn\pi/L,\qquad z_n=e^{i\omega_n P},\qquad b_n=\int_0^P e^{i\omega_n(P-s)}F_n(s)\,ds.
$$

A solution with energy bounded for all $t\ge0$ exists if and only if a $P$-periodic finite-energy state exists. Either condition is equivalent to

$$
 b_n=0\quad(z_n=1),\qquad \sum_{n:\,z_n\ne1}\frac{|b_n|^2}{|1-z_n|^2}<\infty.
$$

When these hold, every finite-energy solution is bounded, though it need not be periodic. For **every** irrational $cP/(2L)$ there is a real forcing of the stated class for which no solution has bounded energy, even though no individual multiplier equals one.

## Depends on

- [Monodromy matrix, Floquet multipliers and Floquet exponents](monodromy-matrix-floquet-multipliers-and-floquet-exponents.md): the homogeneous one-period evolution of each modal oscillator is a rotation; $z_n$ is its complex multiplier in the energy coordinate below. The forced period map is affine rather than linear.

## Proof depends on

- [The sine Hilbert basis of $L^2([0, 1])$](../green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md): scale the sine basis from $[0,1]$. For the real displacement coefficient $u_n$ put $w_n=u_n^\prime+i\omega_n u_n$. Then twice the string energy is $\sum |w_n|^2$. Indeed for smooth zero-endpoint data, integration by parts identifies the positive cosine coefficients of $u_x$ as $(n\pi/L)u_n$, with zero constant coefficient. Apply [Parseval's identity on the circle](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md) to the even $2L$-periodic extension of $u_x$. Only cosine terms remain, so $\|u_x\|_2^2=\sum_{n\ge1}(n\pi/L)^2u_n^2$; density extends the identity to $H_0^1(0,L)$. Conversely an arbitrary $\ell^2$ sequence of $w_n$ gives real velocity coefficients $\operatorname{Re} w_n$ and displacement coefficients $\operatorname{Im}w_n/\omega_n$; the partial sine sums are Cauchy in the energy norm and give that state.
- [Duhamel's formula (variation of constants)](../duhamel-variation-of-constants.md): the modal equation $w_n^\prime=i\omega_n w_n+F_n$ gives $w_n(P)=z_nw_n(0)+b_n$. This solution formula also defines the energy solution: on any part of a period the forcing contributes an $\ell^2$ vector of norm at most $\int_0^P\|F(s,\cdot)\|_2\,ds$ by the triangle inequality and Parseval. Thus boundedness at integer periods is equivalent to boundedness at all positive times. A periodic initial state is a fixed point of the period map by uniqueness and periodicity of the forcing. Its resonant coordinates are arbitrary square-summable data if $b_n=0$ there, and its remaining coordinates must be $b_n/(1-z_n)$. This proves the periodicity criterion. Differences of any two solutions rotate freely and keep their energy norm, so a single bounded solution makes all solutions bounded.

Conversely, assume boundedness and use the solution starting from zero. At period number $k$ a resonant coordinate is $kb_n$, hence boundedness requires $b_n=0$. At a nonresonant coordinate the value is $(1-z_n^k)b_n/(1-z_n)$. Take any finite set of such indices, and average their squared norm over $0\le k<K$. This stays bounded by the uniform squared state norm. Since the average of the powers of any fixed $z_n\ne1$ tends to zero by the finite geometric sum, the limit of the average of $|1-z_n^k|^2$ is two. The uniform bound therefore controls twice every finite partial sum in the criterion; the entire series converges.

For the irrational example put $\alpha=cP/(2L)$. The numbers $z_n=e^{2\pi i n\alpha}$ never equal one, but approach it along arbitrarily large indices: partition the unit interval into $Q$ equal bins and compare $Q+1$ fractional parts of $j\alpha$ to get $1\le n\le Q$ with distance from $n\alpha$ to an integer at most $1/Q$. No finite set of indices can achieve arbitrarily small positive distances. Choose increasing $n_j$ with $|1-z_{n_j}|\le2^{-j}$ and $\omega_{n_j}\ge2/P$. On $[0,P)$ let $F_{n_j}(s)=2^{-j}\cos(\omega_{n_j}s)$, all other coefficients zero, and extend the forcing periodically. Its squared norm over the period is at most $P\sum_j4^{-j}$. For each selected mode the absolute kick is at least $2^{-j}(P/2-1/(2\omega_{n_j}))\ge2^{-j}P/4$, by writing the cosine as two exponentials. Each selected quotient thus has absolute value at least $P/4$, so the summability condition fails.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=224), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.2.2, (6.2.14)–(6.2.15), printed pp. 214–215, for the homogeneous separated wave modes and their superposition. The forced affine period map, the equivalence between bounded and periodic response, and the irrational-period forcing example are deductions here.
