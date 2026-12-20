# Continuation of a stopped martingale-problem solution

Let $E$ be a locally compact, complete, separable metric space. Let $D$ be a linear
subspace of $C_0(E)$, the real continuous functions vanishing at infinity, and let
$A:D\to C_0(E)$ be linear. Suppose the càdlàg martingale problem for $A$ has a solution
unique in law for every initial probability distribution on $E$. Write $P_z$ for its
path law starting at $z\in E$, on the space $S=D([0,\infty),E)$ of right-continuous
paths with left limits, with the Borel $\sigma$-algebra of the Skorokhod $J_1$ topology.
Here the martingale problem uses progressively measurable processes and the natural
filtration of the process for its martingale identities. The ambient filtered probability
spaces have complete, right-continuous filtrations.

On a probability space $(\Omega,\mathcal F,P)$ let $\tau$ be a finite nonnegative random
variable. Let $Z$ be an $E$-valued càdlàg process with $Z_u=Z_{u\wedge\tau}$ for every
$u\ge0$. Suppose that for each $f\in D$ the process

$$
f(Z_u)-f(Z_0)-\int_0^{u\wedge\tau} (Af)(Z_s)\,ds,\qquad u\ge0,
$$

is a martingale in the natural filtration of $Z$. On $\Omega\times S$ take the probability
measure $Q$ specified for $B\in\mathcal F$ and Borel $C\subseteq S$ by

$$
Q(B\times C)=\mathbb E_P[\mathbf 1_B P_{Z_\tau}(C)].
$$

For $t\ge0$ put

$$
Y_t(\omega,w)=
\begin{cases}
Z_t(\omega),& t<\tau(\omega),\\
w(t-\tau(\omega)),& t\ge\tau(\omega).
\end{cases}
$$

Under $Q$, $Y$ solves the càdlàg martingale problem for $A$ with initial law that of
$Z_0$ under $P$. The first marginal of $Q$ is $P$, and $Q$-almost surely
$Y_{t\wedge\tau}=Z_t$ for all $t\ge0$.

## Depends on

- [Martingale problems](../../../../../Probability/markov-chains/martingale-problems/martingale-problems-generic-definition.md)
- [Filtrations and stopping times](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Continuous maps tending to zero at infinity](../../../../../Topology/function-spaces/continuous-functions-vanishing-at-infinity/continuous-maps-tending-to-zero-at-infinity.md)
- [A probability law at every input](../../../../../Probability/kernels/markov-kernels/a-probability-law-at-every-input.md)

## Proof depends on

- [Regular conditional distribution (kernel form)](../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Existence of regular conditional distributions (kernel form)](../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/exists-regular-conditional-distribution.md)
- [Skorokhod space on a bounded interval with the J1 topology](../../../../../Probability/convergence-of-measures/skorokhod-space/skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md)
- [Borel sigma-algebra of D equals the coordinate sigma-algebra; fdd determine laws](../../../../../Probability/convergence-of-measures/skorokhod-space/borel-sigma-algebra-of-d-equals-the-coordinate-s.md)

## Expansion

The remaining ingredients are the measurable dependence of $P_z$ on $z$, the gluing
result for stopped laws used in Lemma 4.6, and identification of laws on the half-line
rather than just on bounded Skorokhod intervals.

## Sources

- L. Döring, L. Gonon, D. J. Prömel and O. Reichmann, *Existence and uniqueness results for time-inhomogeneous time-change equations and Fokker–Planck equations*, J. Theor. Probab. 34 (2021), 173–205. Locators in [arXiv:1812.08579v2](https://arxiv.org/abs/1812.08579v2): §2, pp. 2–3 for path space and the martingale problem; Lemma 4.6 and (4.17)–(4.18), pp. 16–17.
