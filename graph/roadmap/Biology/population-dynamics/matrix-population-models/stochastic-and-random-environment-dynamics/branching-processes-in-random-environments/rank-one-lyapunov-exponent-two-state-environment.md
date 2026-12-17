# Lyapunov exponent for rank-one mean matrices in a two-state Markov environment

**Environment.** Let $s_1, s_2 \in (0, 1]$ with $s_1 s_2 < 1$ and let $(I_n)_{n \ge 0}$ be the stationary Markov chain on $\{1, 2\}$ with transition matrix

$$P_I = \begin{pmatrix} 1 - s_1 & s_1 \\ s_2 & 1 - s_2 \end{pmatrix}, \qquad \pi_I = \Bigl(\frac{s_2}{s_1 + s_2}, \frac{s_1}{s_1 + s_2}\Bigr), \quad I_0 \sim \pi_I,$$

so $s_e$ is the probability of leaving environment $e$. The chain is defined on a probability space $(\Omega,\mathcal F,\mu)$, and every coordinate $I_n$ is measurable. Its full Markov law is specified by

$$
\mu\{I_0=i_0,\ldots,I_n=i_n\}
=
\pi_I(i_0)\prod_{k=0}^{n-1}P_I(i_k,i_{k+1})
$$

for every $n\ge 0$ and every environment history $(i_k)$. Lean encodes environments 1 and 2 by 0 and 1, respectively.

A $p$-type branching process $(Z_n)$ in this environment has mean offspring matrix $M(I_n)$ in generation $n$, where $p$ is a positive integer and $M(1),M(2)$ are nonnegative real $p\times p$ matrices. Its Lyapunov exponent is

$$\varphi_Z = \lim_{n \to \infty} \frac1n \log \lVert M(I_1) \cdots M(I_n) \rVert \quad \text{a.s.}$$

The product is ordered from generation 1 through generation $n$, with the empty product equal to the identity. The matrix norm is the maximum absolute row sum,

$$\lVert A\rVert=\max_{1\le a\le p}\sum_{b=1}^p|A_{ab}|.$$

The limit is taken through natural numbers tending to infinity.

**Corollary.** If $\operatorname{rk} M(e) = 1$ and $\operatorname{tr} M(e) > 0$ for $e \in \{1, 2\}$ and $\operatorname{tr}(M(1)M(2)) > 0$, then the limit defining $\varphi_Z$ exists almost surely and almost surely

$$\varphi_Z = \frac{s_2}{s_1 + s_2}\log \operatorname{tr} M(1) + \frac{s_1}{s_1 + s_2}\log \operatorname{tr} M(2) + \frac{s_1 s_2}{s_1 + s_2}\log\frac{\operatorname{tr}(M(1)M(2))}{\operatorname{tr} M(1)\, \operatorname{tr} M(2)}.$$

For a 1-type process ($p = 1$) the last term vanishes and $\varphi_Z = E\log M(I_0)$; the scalar mean is identified with its trace, so this expectation is $\int_\Omega \log\operatorname{tr}M(I_0(\omega))\,d\mu(\omega)$.

## Expansion

For the rank-one product decomposition see Blath, Hermann and Slowik, Lemma 3.1, equation (3.3); for the stationary pair sum and trace identities see their proof of Corollary 3.2.

Choose $M(e)=u_e v_e^\top$ with both factors entrywise nonnegative. The diagonal pairings
are the positive individual traces. The two cross pairings are nonnegative, and their product
is the positive mixed trace, so each is positive. With this choice the interior of an ordered product contributes
one scalar $v_e^\top u_f$ per transition $e\to f$. The two endpoint vectors contribute a
bounded log norm. To recover the long-run average directly from the finite-history law,
let $g(e,f)=\log(v_e^\top u_f)$ and $r_e=\sum_f P_{ef}g(e,f)$. With
$H(1)=0$ and $H(2)=(r_2-r_1)/(s_1+s_2)$, the conditional mean of
$g(e,f)+H(f)-H(e)$ is the same in both states: $\pi_1r_1+\pi_2r_2$.
The centered increments are bounded martingale differences, and the $H$ terms telescope.
The two directed switch weights are both $s_1s_2/(s_1+s_2)$; combining their logarithms
gives the mixed-trace correction above.

Proof prerequisites:

- [Birkhoff pointwise ergodic theorem (ergodic case)](../../../../../Dynamics/ergodic-theory/birkhoff-ergodic-theorem/birkhoff-pointwise-ergodic.md)

## Sources

- J. Blath, F. Hermann and M. Slowik, "A branching process model for dormancy and seed banks in randomly fluctuating environments", *Journal of Mathematical Biology* (2021), article 17, <https://doi.org/10.1007/s00285-021-01639-6> (PMC8289800). Definition 2.3, Lemma 3.1 and Corollary 3.2.
