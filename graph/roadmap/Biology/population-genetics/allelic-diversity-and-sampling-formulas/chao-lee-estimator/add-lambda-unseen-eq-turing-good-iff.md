# Reconciliation of the add-λ and Turing–Good estimates: the Chao–Lee estimator

A sample of
size $n > 0$ from a population of species sees $N$ distinct species, $n_1$ of them exactly once,
where $n$, $N$ and $n_1$ are taken as real numbers. Let $\widehat U_{TG} = n_1/n$ be the
Turing–Good estimate of the probability mass of the unseen species, and for $\lambda > 0$ and a real
number $T$ of species let

$$\widehat U_\lambda(T) = \frac{(T - N)\lambda}{T\lambda + n},$$

read as $0$ when $T\lambda + n = 0$, be the extended add-$\lambda$ estimate, which adds $\lambda$ to
the count of each of $T$ species. Let

$$\widehat T_{CL}(\gamma^2) = \frac{N}{1 - \widehat U_{TG}}
  + \frac{n\widehat U_{TG}}{1 - \widehat U_{TG}}\,\gamma^2$$

be the Chao–Lee estimator for a squared coefficient of variation $\gamma^2$, and for $n_1 < n$ let

$$\widehat T_\lambda = n\,\frac{N + n_1/\lambda}{n - n_1}.$$

Then:

- if $n_1 < n$, then for every real $T$ with $T\lambda + n \ne 0$,
  $\widehat U_\lambda(T) = \widehat U_{TG}$ if and only if $T = \widehat T_\lambda$; also
  $\widehat T_\lambda\lambda + n \ne 0$ if and only if $N\lambda + n \ne 0$ (as when $N \ge 0$),
  and if $N\lambda + n \ne 0$, then $\widehat U_\lambda(\widehat T_\lambda) = \widehat U_{TG}$; and
  $\widehat T_\lambda = (N + n\widehat U_{TG}/\lambda)/(1 - \widehat U_{TG})
  = \widehat T_{CL}(1/\lambda)$ and $\widehat T_{CL}(0) = N/(1 - \widehat U_{TG})$;

- if $n_1 = n$ and $N \ge 0$, then $1 - \widehat U_{TG} = 0$ (the denominator of
  $\widehat T_{CL}$), $\widehat U_\lambda(T) \ne \widehat U_{TG}$ for every real $T$, and
  $\widehat U_\lambda(T) < 1$ for every $T \ge 0$.

## Sources

- L. Cecconi, A. Gandolfi and C. C. A. Sastri, "A new estimator for the number of species in a population", arXiv:0804.1030v1 (2008), Section 2, Eq. (3) (the Chao–Lee estimator), and Section 3, Eqs. (8)–(9) and Lemma 3.1, which are stated there for the number $T$ of species, with (8) solved for $T$ and (9) dividing by $n - n_1$; the statement for real $T$ with $T\lambda + n \ne 0$ and real $n > 0$, $n_1$ and $N$, the hypothesis $n_1 < n$, the condition $N\lambda + n \ne 0$ for $\widehat T_\lambda$ to be a solution, the value $\widehat T_{CL}(0)$, and the case $n_1 = n$ are derived here.
