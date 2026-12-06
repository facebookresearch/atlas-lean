# Stochastic tunneling limit of the waiting time for two mutations

In the [Moran model with successive neutral mutations](moran-model-with-successive-neutral-mutations.md) with
$m = 2$, let the mutation rates $u_1 > 0$ and $u_2 > 0$ depend on $N$, and suppose that, as $N \to \infty$,

$$Nu_1 \to \lambda \in [0, \infty), \qquad u_2 \to 0, \qquad N\sqrt{u_2} \to \infty.$$

Then $\tau_2 \cdot Nu_1\sqrt{u_2}$ converges in distribution, as $N \to \infty$, to the law on $[0, \infty)$ with density

$$f_2(t) = h(t)\exp\Bigl(-\int_0^t h(s)\,ds\Bigr), \qquad h(s) = \frac{1 - e^{-2s/\lambda}}{1 + e^{-2s/\lambda}},$$

if $\lambda > 0$, and to the exponential law with density $f_2(t) = e^{-t}$ if $\lambda = 0$.

## Remarks

This is Theorem 1 of Durrett, Schmidt and Schweinsberg; $h$ is the hazard function of the limit law. For
$\lambda = 0$ it gives the approximation $P(\tau_2 \le t) \approx 1 - \exp(-Nu_1\sqrt{u_2}\,t)$ for
$1/\sqrt{u_2} \ll N \ll 1/u_1$, their (1.1), which follows from the analysis of Komarova, Sengupta and Nowak (2003),
Iwasa, Michor and Nowak (2004) and Iwasa, Michor, Komarova and Nowak (2005), and which they do not call a theorem
because that argument is not completely rigorous: for example, it uses a branching process approximation without
proving it valid (Section 1). The condition
$N\sqrt{u_2} \to \infty$ is condition (iv) of their Theorem 2 for $m = 2$, which, they explain, ensures that a type
$2$ individual appears before any type $1$ mutation fixes, what Iwasa, Michor and Nowak called stochastic
tunneling (Section 1, after Theorem 2).

## Proof sketch

Durrett, Schmidt and Schweinsberg's proof (Section 2). At time $s$ each of the $X_1(s)$ type $1$ individuals
mutates to type $2$ at rate $u_2$, so $P(\tau_2 > t) = E\exp(-u_2\int_0^t X_1(s)\,ds)$, their (2.1). Before $\tau_2$,
$X_1$ is a time change of a branching process with immigration $Y$, which jumps from $k$ to $k + 1$ at rate
$k + Nu_1$ and to $k - 1$ at rate $k$, with clock $T(t) = \int_0^t (N - X_1(s))/N\,ds$; by Doob's maximal inequality
for the submartingale $X_1$, the maximum of $X_1$ up to time $t/(Nu_1\sqrt{u_2})$ is $o(N)$ in probability
(Lemma 2.1), so it suffices to treat $Y$. For a single type $1$ individual with no further type $1$ mutations,
Kolmogorov's backward equation gives $g_2' = -u_2g_2 - g_2^2 + u_2$ for $g_2(t) = Q_1(\tau_2 \le t)$, (2.2), whose
solution satisfies $g_2(t) \sim \sqrt{u_2}(1 - e^{-2s})/(1 + e^{-2s})$ when $t\sqrt{u_2} \to s$, (2.4). Type $1$
mutations form a Poisson process of rate $Nu_1$, and by thinning, $Q(\tau_2 \le t) = 1 - \exp(-Nu_1\int_0^t g_2(s)\,ds)$
(Lemma 2.2); changing variables in its density and letting $N \to \infty$ gives $f_2$.

## Expansion

The following are derived here, not stated in the sources.

- For $\lambda > 0$, $h(s) = \tanh(s/\lambda)$ and $\int_0^t h(s)\,ds = \lambda\log\cosh(t/\lambda)$, so the limit law has
  tail $\cosh(t/\lambda)^{-\lambda}$ and density $f_2(t) = \tanh(t/\lambda)\cosh(t/\lambda)^{-\lambda}$. As
  $\lambda \to 0$ the tail tends to $e^{-t}$ for each $t > 0$, the case $\lambda = 0$, since
  $\lambda\log\cosh(t/\lambda) = t - \lambda\log 2 + \lambda\log(1 + e^{-2t/\lambda})$.
- With $u_1 = u_2 = u$, the conditions read $N^{-2} \ll u$ and $Nu \to \lambda$; with $\lambda = 0$, the scaling
  is $Nu^{3/2}\tau_2$.

## Depends on

- [Moran model with successive neutral mutations](moran-model-with-successive-neutral-mutations.md)

## Proof depends on

- [Thinning with a position-dependent retention probability](../../../../Probability/point-processes/poisson-point-processes/thinning-with-position-dependent-retention.md)

## Sources

- R. Durrett, D. Schmidt and J. Schweinsberg, "A waiting time problem arising from the study of multi-stage
  carcinogenesis", *Ann. Appl. Probab.* 19 (2009), 676–718, <https://doi.org/10.1214/08-AAP559>, Section 1,
  Theorem 1 and (1.1), and Section 2, (2.1)–(2.5), Lemmas 2.1 and 2.2 (the proof), read in the electronic reprint
  of the published article, arXiv:0707.2057v3, which differs from it only in pagination and typographic detail.
