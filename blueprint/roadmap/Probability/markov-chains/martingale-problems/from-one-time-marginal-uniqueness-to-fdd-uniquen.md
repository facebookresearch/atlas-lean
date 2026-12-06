# Uniqueness of one-time marginals implies uniqueness of finite-dimensional distributions for martingale problems

Let $E$ be a metric space with its Borel σ-field $\mathcal E$, and let $A$ be a set of pairs $(f,g)$ of bounded Borel real-valued functions on $E$. Fix one path class, continuous or càdlàg. Suppose that **for every probability law** $\mu$ on $(E,\mathcal E)$, any two solutions of the $(A,\mu)$ [martingale problem](martingale-problems-generic-definition.md) in this class have the same law at each deterministic time. Then any two such solutions with the same initial law $\nu$ have the same finite-dimensional distributions. For $r$ coordinates this means equality on $(E^r,\mathcal E^{\otimes r})$: coordinate measurability makes the tuple measurable into this product σ-field. If $E$ is separable, the product σ-field is the Borel σ-field of the finite product topology, since open rectangles from a countable base form a base there.

## Shifting under a bounded past density

Take a solution $X$ on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Fix a deterministic $s\ge0$ and a bounded, nonnegative, $\mathcal F_s$-measurable $Z$ with $m=\mathbb E_P Z>0$. Set $Q(D)=\mathbb E_P[Z\mathbf1_D]/m$. This is a probability measure, $Q\ll P$, and integration gives $\mathbb E_Q U=\mathbb E_P[ZU]/m$ for bounded measurable $U$ (first for indicators, then for simple functions and bounded limits).

Put $Y_t=X_{s+t}$ and $\mathcal G_t=\mathcal F_{s+t}$. Then $Y$ is adapted, and shifting a continuous or càdlàg path preserves its path class; a $P$-null exception is also $Q$-null. Its initial law is

$$\mu_Z(B)=Q(X_s\in B)=\frac{\mathbb E_P[Z\mathbf1_{\{X_s\in B\}}]}{m},\qquad B\in\mathcal E.$$

For $(f,g)\in A$ write $M_t=f(X_t)-f(X_0)-\int_0^t g(X_a)\,da$. By translation in the time integral, the compensator-subtracted process for $Y$ is $N_t=M_{s+t}-M_s$. In particular $N_t$ is $\mathcal G_t$-measurable, and $|N_t|\le 2\lVert f\rVert_\infty+t\lVert g\rVert_\infty$ gives integrability under $Q$ at every finite time. For $0\le u\le v$ and any bounded real $\mathcal G_u$-measurable $H$,

$$
\begin{aligned}
\mathbb E_Q\!\left[H\left(f(Y_v)-f(Y_u)-\int_u^v g(Y_a)\,da\right)\right]
&=m^{-1}\mathbb E_P[(ZH)(M_{s+v}-M_{s+u})]\\
&=0.
\end{aligned}
$$

Indeed $ZH$ is bounded and $\mathcal F_{s+u}$-measurable, so the last equality is the martingale property at two deterministic times. Thus $N$ is a $Q$-martingale, and $Y$ solves the $(A,\mu_Z)$ problem in the same path class. This uses neither a Markov property nor a shift at a stopping time.

## Induction on the number of observations

Fix any two solutions $X,X'$ with initial law $\nu$, on possibly different spaces with expectations $\mathbb E,\mathbb E'$. For ordered times $0\le t_1\le\cdots\le t_r$ and arbitrary bounded nonnegative Borel functions $h_i$, we prove equality of the expectations of $\prod_{i=1}^r h_i(X_{t_i})$ and its primed counterpart. For $r=1$ this is the one-time hypothesis at $\nu$; at time zero it also follows directly from the initial law.

For $r\ge2$, assume the assertion for $r-1$ observations. Put $s=t_{r-1}$, $Z=\prod_{i<r}h_i(X_{t_i})$, and define $Z'$ using $X'$. These weights are measurable at time $s$ on their respective spaces. The induction hypothesis gives $\mathbb E Z=\mathbb E' Z'=m$. If $m=0$, both nonnegative weights vanish almost surely on their respective spaces, so both $r$-factor expectations are zero without defining a tilted measure.

If $m>0$, apply the **same $r-1$ observation hypothesis** for each $B\in\mathcal E$, replacing the last test $h_{r-1}$ by $h_{r-1}\mathbf1_B$ at time $s$. This gives

$$\mathbb E[Z\mathbf1_{\{X_s\in B\}}]=\mathbb E'[Z'\mathbf1_{\{X'_s\in B\}}].$$

Thus both the numerators and the normalizing constants agree: the two shifted solutions under their respective tilts $Q,Q'$ have exactly the same initial law $\mu_Z$. This is why uniqueness is assumed for every initial law, not just $\nu$. Apply the one-time hypothesis at $\mu_Z$ and lag $d=t_r-s\ge0$. Multiplying the resulting identity by $m$ gives

$$\mathbb E[Z h_r(X_{t_r})]=m\mathbb E_Q[h_r(Y_d)]=m\mathbb E_{Q'}[h_r(Y'_d)]=\mathbb E'[Z'h_r(X'_{t_r})].$$

This closes the induction, including repeated times ($d=0$); unordered observations are treated by permuting times and their test functions together.

Take $h_i=\mathbf1_{B_i}$. The two joint laws agree on every measurable rectangle, or equivalently the two processes assign the same probability to each finite-coordinate cylinder $\bigcap_i\{X_{t_i}\in B_i\}$ and its primed counterpart. Rectangles form a π-system generating $\mathcal E^{\otimes r}$. The class of sets on which the two probability measures agree contains the whole space and is closed under complements and countable disjoint unions. The π–λ theorem therefore gives equality on the entire finite product σ-field. No larger path-space σ-field or existence of solutions is needed for this conclusion.

## Why equal marginals of two processes alone do not suffice

Let $B$ be a fair bit. One process is constantly $B$; another equals $B$ before time $1/2$ and $1-B$ from time $1/2$ onward. Both have càdlàg paths and fair one-time marginals at every time. Yet the event that the observations at $0$ and $1$ agree has probability $1$ for the first process and $0$ for the second. Equal marginals for this pair say nothing about all solutions started at the tilted laws; the example is not a counterexample to the theorem.

## Depends on

- [Martingale problems](martingale-problems-generic-definition.md)

## Proof depends on

- [Dynkin's π–λ theorem](../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)

## Expansion

The reusable shift lemma concerns **every** bounded nonnegative past density of positive mean and identifies the new initial law. Only its application to product weights is specific to the induction.

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://onlinelibrary.wiley.com/doi/book/10.1002/9780470316658>, Ch. 4 (from one-dimensional to finite-dimensional uniqueness).
