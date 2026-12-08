# Conditioning a function of the future on the present

In the setting of [stopping times built from stopping decisions](decision-stopping-times.md), that is, for an $\mathbb{R}^d$-valued process
$X = (X_m)_{m=0}^{N}$ on $(\Omega, \mathcal F, P)$ with $\mathcal F_m = \sigma(X_0, \dots, X_m)$ and the one-step Markov property
$E[f(X_{m+1}) \mid \mathcal F_m] = E[f(X_{m+1}) \mid \sigma(X_m)]$ almost surely for every $m < N$ and bounded Borel $f$, let
$n < N$, let $f_{n+1}, \dots, f_N$ be measurable stopping decisions with $f_N \equiv 1$, let $\tau_{n+1}$ be the stopping time they build, and let $g$ be the
reward of that setting. Then there is a Borel $h : \mathbb{R}^d \to \mathbb{R}$ such that $h(X_n)$ is integrable and is a version of both
[conditional expectations](../../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
$E[g(\tau_{n+1}, X_{\tau_{n+1}}) \mid \mathcal F_n]$ and $E[g(\tau_{n+1}, X_{\tau_{n+1}}) \mid \sigma(X_n)]$; in particular the two agree almost surely.

## Depends on

- [Stopping times built from stopping decisions](decision-stopping-times.md)
- [Conditional expectation given a σ-field](../../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Doob–Dynkin lemma](../../../../MeasureTheory/measurable-spaces/factorization-of-measurable-functions/exists-eq-measurable-comp.md)
- [Dynkin's π–λ theorem](../../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)

The proof shows that every integrable $Z = \Phi(X_{n+1}, \dots, X_N)$ with $\Phi : (\mathbb{R}^d)^{N-n} \to \mathbb{R}$ Borel has a present version (defined
below), and then applies this to $g(\tau_{n+1}, X_{\tau_{n+1}})$. For an integrable random variable $Z$, say that $Z$ *has a present version* if
there is a Borel $h$ with $h(X_n)$ integrable and $\int_B Z\,dP = \int_B h(X_n)\,dP$ for every $B \in \mathcal F_n$. Such an $h(X_n)$ is
$\sigma(X_n)$-measurable, hence $\mathcal F_n$-measurable, and satisfies the defining identity on $\mathcal F_n$ and on its sub-σ-field
$\sigma(X_n)$, so it is a version of both conditional expectations. Two facts are used throughout. (i) If $h(X_n)$ and $k(X_n)$ are
integrable with $\int_B h(X_n) \ge \int_B k(X_n)$ for every $B \in \sigma(X_n)$, then $h(X_n) \ge k(X_n)$ almost surely (take
$B = \{h(X_n) < k(X_n)\}$). (ii) By the Doob–Dynkin lemma, a $\sigma(X_m)$-measurable real random variable is $g(X_m)$ for a Borel $g$.

1. *Product cylinders.* Let $A_{n+1}, \dots, A_N \subseteq \mathbb{R}^d$ be Borel, $Z_N = 1$, $g_N = 1$ and $Z_m = \prod_{j=m+1}^{N}\mathbf 1_{A_j}(X_j)$ for
   $n \le m < N$. We show by backward induction on $m = N, N - 1, \dots, n$ that there is a Borel $g_m : \mathbb{R}^d \to [0, 1]$ with
   $\int_B Z_m\,dP = \int_B g_m(X_m)\,dP$ for every $B \in \mathcal F_m$; for $m = N$ both sides are $P(B)$. Given the claim for $m + 1 \le N$, put
   $f = \mathbf 1_{A_{m+1}}g_{m+1}$, a Borel function with values in $[0, 1]$. For $B \in \mathcal F_m$ the set $B \cap \{X_{m+1} \in A_{m+1}\}$ lies in
   $\mathcal F_{m+1}$ and $Z_m = \mathbf 1_{A_{m+1}}(X_{m+1})Z_{m+1}$, so $\int_B Z_m = \int_{B \cap \{X_{m+1} \in A_{m+1}\}} Z_{m+1}$ $= \int_B f(X_{m+1})$. By the
   one-step Markov property a version $Y$ of $E[f(X_{m+1}) \mid \sigma(X_m)]$ is also a version of $E[f(X_{m+1}) \mid \mathcal F_m]$, so
   $\int_B f(X_{m+1}) = \int_B Y$ for $B \in \mathcal F_m$. By (ii) $Y = g(X_m)$ for a Borel $g$; by (i) $0 \le Y \le 1$ almost surely, so
   $g_m = \min(\max(g, 0), 1)$ satisfies $g_m(X_m) = Y$ almost surely, and the claim holds for $m$. At $m = n$ it says that $Z_n$ has a present
   version.
2. *Indicators.* Let $\mathcal G = \sigma(X_{n+1}, \dots, X_N)$ and let $C(A)$ say that $\mathbf 1_A$ has a present version with values in $[0, 1]$, for
   $A \in \mathcal G$. The sets $\{X_{n+1} \in A_{n+1}, \dots, X_N \in A_N\}$ with Borel $A_j$ form a π-system generating $\mathcal G$, and $C$ holds on them by
   step 1 and for $\emptyset$ (take $h = 0$). If $C(A)$ holds with $h$, then $C(\Omega \setminus A)$ holds with $1 - h$. If $A_1, A_2, \dots \in \mathcal G$ are
   pairwise disjoint with $C(A_i)$ given by $h_i$, then $h = \min(\sum_i h_i, 1)$ works for $A = \bigcup_i A_i$: for $B \in \mathcal F_n$ the monotone
   convergence theorem gives $\int_B \sum_i h_i(X_n) = \sum_i P(A_i \cap B) = P(A \cap B) \le 1$, and with $B = \Omega$ this shows that $\sum_i h_i(X_n)$
   is integrable, then by (i) it is at most $1$ almost surely, so the truncation changes it only on a null set. Applying Dynkin's π–λ theorem
   to $\Omega$ with the σ-algebra $\mathcal G$ gives $C(A)$ for every $A \in \mathcal G$.
3. *Nonnegative functions.* By linearity, every nonnegative $\mathcal G$-measurable simple function has a present version, which is nonnegative
   almost surely by (i). If $Z \ge 0$ is $\mathcal G$-measurable and integrable, the $\mathcal G$-measurable simple functions
   $s_k = \min(k, 2^{-k}\lfloor 2^kZ\rfloor)$ increase to $Z$; let $h_k(X_n)$ be present versions. By (i) applied to $s_{k+1} - s_k \ge 0$ the sequence
   $h_k(X_n)$ is almost surely nondecreasing and nonnegative; after changing the $h_k(X_n)$ on a null set they increase everywhere to a
   $[0, \infty]$-valued limit $W$. For $B \in \mathcal F_n$ the monotone convergence theorem, applied to $s_k\mathbf 1_B$ and to $h_k(X_n)\mathbf 1_B$,
   gives $\int_B Z = \lim_k\int_B s_k = \lim_k\int_B h_k(X_n) = \int_B W$; with $B = \Omega$, $W$ is integrable and so finite almost surely. Let
   $h = \limsup_k \max(h_k, 0)$ where this limit superior is finite and $h = 0$ elsewhere: $h$ is real-valued and Borel, and $h(X_n) = W$
   almost surely, so $h(X_n)$ is integrable and $\int_B Z = \int_B h(X_n)$ for every $B \in \mathcal F_n$.
4. *Integrable functions.* $Z = \Phi(X_{n+1}, \dots, X_N)$ is $\mathcal G$-measurable because $\Phi$ is Borel; $Z^+$ and $Z^-$ are $\mathcal G$-measurable,
   nonnegative and integrable, and if $h^\pm$ give their present versions then $h^+ - h^-$ gives one for $Z$.
5. *The reward at $\tau_{n+1}$.* $\tau_{n+1}$ is determined by $X_{n+1}, \dots, X_N$, so $g(\tau_{n+1}, X_{\tau_{n+1}}) = \Phi(X_{n+1}, \dots, X_N)$ for a
   Borel $\Phi$, and $|g(\tau_{n+1}, X_{\tau_{n+1}})| \le \sum_{m=n+1}^{N}|g(m, X_m)|$ is integrable; step 4 gives its present version.

## Sources

- S. Becker, P. Cheridito and A. Jentzen, "Deep optimal stopping", *Journal of Machine Learning Research* 20(74):1–25, 2019, <https://jmlr.org/papers/v20/18-232.html>, proof of Theorem 1 (p. 4): they deduce from the Markov property of $X$ that $h_n(X_n)$, a version of $E[g(\tau_{n+1}, X_{\tau_{n+1}}) \mid X_n]$, is also a version of $E[g(\tau_{n+1}, X_{\tau_{n+1}}) \mid \mathcal F_n]$.
