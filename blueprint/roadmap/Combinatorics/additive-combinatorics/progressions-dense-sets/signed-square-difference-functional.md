# The signed square-difference functional

Let $[N]=\{1,\ldots,N\}$, $N\ge 1$. Fix the tuple construction as defined in the claimed preprint, Prop. 3.1 (p. 8): $V=(S_{24})^{161}$, $d=|V|$, and, for each sufficiently large prime $p$, the full probability law $\mu_p$ on $\mathbb F_p^V$ and its exceptional submeasure $\varepsilon_p\le\mu_p$ of mass $\eta_p$. The mass, conditional-mixing and reflection thresholds named on the other pages of this sequence are the conditions on $p$ as defined in the claimed preprint, Prop. 3.1 (p. 8). Fix the threshold $P$ as defined in the claimed preprint, (7.1) (p. 35). Write $\beta=10^{-5}$, $\gamma=1/64$, $Q=N^\beta$, and $\mathcal P_N=\{p\text{ prime}:P\le p\le Q\}$.

For a finite prime set $S\subseteq\mathcal P_N$ put $X_S=\prod_{p\in S}\mathbb F_p$. A character is indexed by $\xi=\sum_{p\in S}a_p/p\pmod 1$; its conductor $q(\xi)$ is its reduced denominator, with $q(0)=1$. Write $e(t)=\exp(2\pi i t)$ and $\chi_\xi(z)=\prod_{p\in S}e(a_p z_p/p)$. On a nonempty integer interval $I$ the lift of $f$ with cutoff $R\ge1$ is

$$
L_{I,S,R} f(z)=\sum_{q(\xi)\le R}\left(\frac1{|I|}\sum_{n\in I} f(n)e(-n\xi)\right)\chi_\xi(z),
$$

where the sum runs over characters of $X_S$. For one function $g_v$ per slot, put

$$
Z_S((g_v)_v)=\int\prod_{v\in V}g_v(z_v)\,d\!\bigotimes_{p\in S}\mu_p,\qquad Y(N,A)=Z_{\mathcal P_N}(L_{[N],\mathcal P_N,Q}\mathbf1_A).
$$

A single argument of $Z$ is used in every slot. The empty product space is a singleton with mass one. Write $\mathcal Y(N)$ for the maximum of $Y(N,A)$ over $A\subseteq[N]$ with no positive integer square difference. Two further fixed parameters are $\tau=\beta\gamma/(1000(d+1))$ and $\sigma_0=\gamma\tau/4$.

For $n\ge1$ and any finite family $J$ of primes $p$ for which $\mu_p$ and $\varepsilon_p$ are fixed above, write $Y_J(n,A)=Z_J(L_{\{0,\ldots,n-1\},J,\lfloor n^\beta\rfloor}\mathbf1_A)$ for $A\subseteq\{0,\ldots,n-1\}$.

This step follows the argument of a 2026 unrefereed preprint.

## Depends on

- Finite products of prime fields, characters of finite abelian groups, and the full tuple laws of Proposition 3.1.

## Sources

- OpenAI, [“A power saving for square-difference-free sets”](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-power-saving-for-square-difference-free-sets-September-24-2026/paper.pdf#page=18), September 24, 2026, Proposition 3.1 (p. 8), (4.1) (p. 18), §5 (p. 23), (7.1)–(7.4) (pp. 35–36), and (9.2) (p. 44).
- [Definition of the diagonal set functional](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/Endpoint.lean#L64-L69), in the accompanying public formalization.
- [Fourier polynomial of the truncated lift](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/PairBridge.lean#L62-L86), in the accompanying public formalization.
- [Cutoffs and exponents](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/PowerParameters.lean#L13-L25), in the accompanying public formalization.
