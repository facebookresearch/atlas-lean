# Clone number and Simpson index at tumor recurrence

**Model.** Let $n\ge1$ be an integer. At treatment start a tumor consists of $n$ drug-sensitive
cells forming a subcritical birth-death process $Z_0^n$ with birth rate $r_0 \ge 0$, death rate
$d_0$ and net rate $\lambda_0 = r_0-d_0<0$. Conditional on the sensitive history, the resistant
mutants arrive in a Poisson process of intensity $Z_0^n(t)n^{-\alpha}$, where $0<\alpha<1$. Each
mutant founds a clone that is a supercritical birth-death process with birth rate $r_1$, death
rate $d_1\ge0$ and net rate $\lambda_1=r_1-d_1>0$. The clones evolve with independent noise,
independent of that history and of the arrivals. Let $Z_1^n$ be the resistant population and

$$
\gamma_n=\inf\{t\ge0:Z_1^n(t)\ge n\}
$$

be the recurrence time, with $\gamma_n=\infty$ if $Z_1^n$ never reaches $n$. Let $\zeta_n$ be the
solution of $\mathbb E[Z_1^n(t)]=n$, where

$$
\mathbb E[Z_1^n(t)]
 =\Phi_1^n(t)
 =\frac{n^{1-\alpha}e^{\lambda_1t}}{\lambda_1-\lambda_0}
   \bigl(1-e^{(\lambda_0-\lambda_1)t}\bigr).
$$

Let $I_n(t)$ be the number of mutant clones born before $t$ that never go extinct,
$\widehat I_n(t)$ the number born before $t$ and alive at $t$, and
$R_n(t)=\sum_i(X_{i,n}(t)/Z_1^n(t))^2$ the Simpson index of resistant clone sizes
$X_{i,n}(t)$, with $R_n(t)=0$ when $Z_1^n(t)=0$. Under the model's stochastic noise law, the following limits hold.

**1. Resistant mean.** For every $n\ge1$ and $t\ge0$,
$\mathbb E[Z_1^n(t)]=\Phi_1^n(t)$.

**2. Recurrence scale.** As $n\to\infty$,
$\zeta_n\sim(\alpha/\lambda_1)\log n$.

**3. Recurrence time.** For every $\varepsilon>0$ and $u<(1-\alpha)/2$,

$$
\mathbb P\!\left(n^u|\gamma_n-\zeta_n|>\varepsilon\right)\longrightarrow0.
$$

**4. Surviving-clone count.** For every $\varepsilon>0$ and
$u<\min\{(1-\alpha)/2,-\lambda_0\alpha/(2\lambda_1)\}$,

$$
\mathbb P\!\left(
  n^u\left|\frac{I_n(\gamma_n)}{n^{1-\alpha}}+
    \frac{\lambda_1}{\lambda_0r_1}\right|>\varepsilon\right)\longrightarrow0.
$$

**5. Living-clone count.** The same limit holds with $\widehat I_n(\gamma_n)$ in place of
$I_n(\gamma_n)$ for every $\varepsilon>0$ and
$u<\min\{(1-\alpha)/2,-\lambda_0\alpha/(2\lambda_1),\alpha\}$.

**6. Simpson index.** For every $\varepsilon>0$ and
$u<\min\{\alpha/4,(1-\alpha)/4\}$,

$$
\mathbb P\!\left(
  n^u\left|n^{1-\alpha}R_n(\gamma_n)-
    \frac{2r_1(\lambda_1-\lambda_0)^2}{
      \lambda_1(2\lambda_1-\lambda_0)}\right|>\varepsilon\right)\longrightarrow0.
$$

In items 3–6 each deviation event also includes $\{\gamma_n=\infty\}$.

## Remarks

The source prints wider ranges of $u$ for items 5 and 6 (Section 3.1). For item 5 it states the range
of item 4, $u<\min\{(1-\alpha)/2,-\lambda_0\alpha/(2\lambda_1)\}$ (Corollary 1, Eq. (3.3)); for
item 6 it states $u<\min\{(1-\alpha)/4,(\lambda_1-\lambda_0)\alpha/(2\lambda_1)\}$ (Theorem 3,
Eq. (3.6)). Its proofs give only the ranges above: the bound of Proposition 1, used for Corollary 1,
also needs $u<\alpha$, and Lemma 5 of Section 6.4 assumes $u<\min\{\alpha/4,(1-\alpha)/4\}$.

## Expansion

Mutant clones arrive as a Cox process with intensity $Z_0^n(s)n^{-\alpha} \approx n^{1-\alpha}e^{\lambda_0 s}$, each surviving forever with probability $\lambda_1/r_1$, so the expected number of surviving clones is $\frac{\lambda_1}{r_1}\int_0^\infty n^{1-\alpha}e^{\lambda_0 s}\,ds = -\lambda_1 n^{1-\alpha}/(\lambda_0 r_1)$ (the fraction arriving after a fixed time $T$ tends to $e^{\lambda_0T}$, which can be made arbitrarily small by taking $T$ large). A surviving clone born at time $s$ has size of order $e^{\lambda_1(t-s)}$ times an exponential random variable, so for a fixed birth time $s$ its share of $Z_1^n$ at recurrence is of order $n^{-(1-\alpha)}$ (a clone born just before recurrence has a share of only about $1/n$), and the sum of squared shares gives the Simpson constant from the second moment of the exponential limit and the arrival profile. Concentration follows from second-moment bounds at the deterministic time $\zeta_n$ together with the polynomial closeness of $\gamma_n$ to $\zeta_n$ (Theorem 1). Clones that are alive at $\gamma_n$ but doomed are negligible because a doomed supercritical clone behaves as a subcritical one with birth and death rates swapped (Proposition 1).

So at recurrence about $-\lambda_1 n^{1-\alpha}/(\lambda_0 r_1)$ resistant clones are present, and the Simpson index is of order $n^{-(1-\alpha)}$ with an explicit constant; both concentrate at polynomial rates in a single sample.

## Sources

- K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient, single
  time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5) (2024),
  51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1: Section 2.1
  and Eq. (2.1) with $\beta=1$ (model and recurrence time), Section 2.2 and Eq. (2.2) (clone numbers
  and Simpson index), Section 2.3 and Eq. (2.3) ($\Phi_1^n$, $\zeta_n$), Theorem 1 and Eq. (3.1)
  (item 3), Theorem 2 and Eq. (3.2) (item 4), Corollary 1, Eq. (3.3) and Proposition 1 (item 5),
  Theorem 3, Eq. (3.6) and Lemma 5 of Section 6.4 (item 6).
