# The Erlang C formula for a real number of servers

For real $0<a<s$, define the continued Erlang C formula by

$$
C(s,a)=\left(\int_0^\infty at(1+t)^{s-1}e^{-at}\,dt\right)^{-1}.
$$

At an integer $s=n$, this is the Erlang-C delay probability of the M/M/$n$ queue with offered load $a$ and $\rho=a/n$:

$$
C(n,a)=\frac{a^n/[n!(1-\rho)]}{\sum_{k=0}^{n-1}a^k/k!+a^n/[n!(1-\rho)]}.
$$

For fixed $a>0$, $C(s,a)$ is strictly decreasing in $s>a$. Under square-root staffing, for every fixed $\beta>0$,

$$
\lim_{a\to\infty}C(a+\beta\sqrt a,a)
=\theta(\beta):=\left(1+\beta\frac{\Phi(\beta)}{\varphi(\beta)}\right)^{-1},
$$

where $\Phi$ and $\varphi$ are the standard normal distribution function and density. The server parameter in this limit is real; no rounding is needed.

## Proof

For a nonnegative integer $m$, set $J_m=\int_0^\infty a(1+t)^m e^{-at}\,dt$. Integration by parts gives $J_0=1$ and $J_m=1+(m/a)J_{m-1}$ for $m\ge1$, hence $J_m=(m!/a^m)\sum_{k=0}^m a^k/k!$. Since $t=(1+t)-1$, the reciprocal of $C(n,a)$ is $J_n-J_{n-1}$, which gives the displayed delay probability. At fixed $a$, the defining integral is finite and positive and its integrand increases strictly with $s$ at every $t>0$, so its reciprocal decreases strictly. At $s=a+\beta\sqrt a$ the Laplace limit gives the limit of that same integral. Its limit is positive, so taking reciprocals gives $\theta(\beta)$.

## Remarks

Monotonicity in the offered load $a$ **at fixed $\beta$** is a different question. Janssen, van Leeuwaarden and Zwart pose it as Conjecture 2 in their *Queueing Systems* note. D’Auria’s preprint (Theorem 1) states: “The function $C(a+\beta\sqrt a,a)$ is strictly decreasing in $a$ for any fixed $\beta>0$. In particular, for any $a>0$, $C(a+\beta\sqrt a,a)>C_*(\beta)$.” Here $C_*(\beta)=\theta(\beta)$. D’Auria compares the tails of $(1+X_a)^{\sqrt a}$, where $X_a$ has density $at(1+t)^{a-1}e^{-at}$ for $t>0$. The integral-limit proof above does not require this comparison.

## Depends on

- [The Erlang-C delay probability and the mean wait in the M/M/s queue](erlang-c-delay-probability-and-mean-wait.md)
- [Standard normal CDF](../../central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md)

## Proof depends on

- [Laplace limit of the Erlang C integral](erlang-c-integral-laplace-limit.md)

## Sources

- A. J. E. M. Janssen, J. S. H. van Leeuwaarden and B. Zwart, [“A lower bound for the Erlang C formula in the Halfin–Whitt regime”](https://doi.org/10.1007/s11134-011-9244-z), *Queueing Systems* 68 (2011), 361–363: (1) is the integer delay probability, (3) the Halfin–Whitt limit, and (5) the continuation; p. 363 distinguishes monotonicity in $s$ from Conjecture 2.
- The same authors, [“Refining Square-Root Safety Staffing by Expanding Erlang C”](https://doi.org/10.1287/opre.1110.0991), *Operations Research* 59 (2011), 1512–1522, §2: bounds and the limit for the continuous extension.
- B. D’Auria, [“A short note on the monotonicity of the Erlang C formula in the Halfin–Whitt regime”](https://arxiv.org/abs/1112.3689v1), arXiv:1112.3689v1 (2011), equations (3)–(4) and Theorem 1 with its proof, equations (5)–(7).
