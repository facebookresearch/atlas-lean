# T-duality of the compactified closed string spectrum

For a closed bosonic string with one dimension curled into a circle of radius $R$, exchanging momentum and winding numbers maps the spectrum at radius $R$ onto the spectrum at radius $\alpha'/R$, level by level and with the same degeneracies. At the self-dual radius $\sqrt{\alpha'}$ extra massless vector states appear.

Let $\alpha' > 0$ and $R > 0$. In the light-cone description of the closed bosonic string in $26$ dimensions with one spatial direction compactified on a circle of radius $R$, a state carries a momentum number $n \in \mathbb{Z}$, a winding number $w \in \mathbb{Z}$, and oscillator levels $N, \tilde N \in \mathbb{Z}_{\ge 0}$, subject to the level-matching condition $N - \tilde N = n w$. Its mass in the remaining $25$ dimensions is given by

$$
M^2 = \Big(\frac{n}{R}\Big)^2 + \Big(\frac{w R}{\alpha'}\Big)^2 + \frac{2}{\alpha'}\big(N + \tilde N - 2\big) ,
$$

and the number of independent states with given $(n, w, N, \tilde N)$ is $d(N)\, d(\tilde N)$, where $d(N)$ is the number of states of $24$ transverse oscillator families at level $N$, the coefficient of $q^N$ in $\big(\sum_{k \ge 0} p(k)\, q^k\big)^{24}$, where $p(k)$ counts the ordinary integer partitions of $k$, independent of $R$.

1. The map $(n, w, N, \tilde N) \mapsto (w, n, N, \tilde N)$ is a bijection from the allowed quadruples at radius $R$ onto those at radius $\alpha'/R$. It preserves level matching, degeneracy, and the mass: $M^2_{R}(n, w, N, \tilde N) = M^2_{\alpha'/R}(w, n, N, \tilde N)$. Hence the mass spectra with multiplicities at $R$ and at $\alpha'/R$ coincide. For every fixed pair of levels and every mass squared, this bijection keeps the individual oscillator configurations unchanged.
2. For all $n, w$: $(n/R)^2 + (wR/\alpha')^2 \ge 2|nw|/\alpha'$, with equality if and only if $|n|\alpha' = |w| R^2$.
3. The states with $(n, w) = \pm(1, 1)$, $(N, \tilde N) = (1, 0)$ and with $(n, w) = \pm(1, -1)$, $(N, \tilde N) = (0, 1)$ satisfy level matching and have $M^2 = (1/R - R/\alpha')^2$. They are massless if and only if $R = \sqrt{\alpha'}$, the fixed point of $R \mapsto \alpha'/R$.

At each of the four labels there are 24 oscillator states; exactly 23 have their level-one excitation in a noncompact transverse direction. The single-sector counts are d(0)=1 and d(1)=24.

The tachyon $N = \tilde N = 0$, $n = w = 0$ with $M^2 = -4/\alpha'$, with multiplicity one, is part of the bosonic spectrum on both sides of the duality.

## Sources

- K. Kikkawa and M. Yamasaki, "Casimir effects in superstring theories", *Physics Letters B* 149 (1984), 357–360. [doi:10.1016/0370-2693(84)90423-4](https://doi.org/10.1016/0370-2693%2884%2990423-4)
- N. Sakai and I. Senda, "Vacuum Energies of String Compactified on Torus", *Progress of Theoretical Physics* 75 (1986), 692–705. [doi:10.1143/PTP.75.692](https://doi.org/10.1143/PTP.75.692)
- A. Giveon, M. Porrati and E. Rabinovici, "Target space duality in string theory", *Physics Reports* 244 (1994), 77–202. [doi:10.1016/0370-1573(94)90070-1](https://doi.org/10.1016/0370-1573%2894%2990070-1)
- D. Tong, *String Theory*, University of Cambridge Part III lecture notes (version of January 2009): Sec. 8.2, the momentum and winding numbers, level matching $N - \tilde N = nm$ (Eq. (8.5)) and the mass formula (Eq. (8.6)), pp. 202–203; Sec. 8.2.3, the massless spin-1 states at $R = \sqrt{\alpha'}$, pp. 205–206; Sec. 8.3, the invariance of (8.6) under $R \leftrightarrow \alpha'/R$ with $m \leftrightarrow n$ (Eqs. (8.7)–(8.8)), p. 206. Tong's winding number $m$ is the page's $w$. https://www.damtp.cam.ac.uk/user/tong/string/string.pdf
- L. Susskind, The Theoretical Minimum, String Theory (Fall 2010), lecture 9, "Strings in compact dimensions", and lecture 10, "T-duality, D-branes and modeling field theories". [lecture page](https://theoreticalminimum.com/courses/string-theory-and-m-theory/2010/fall/lecture-9)
