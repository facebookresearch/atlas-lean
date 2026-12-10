# Poisson occupancy of the M/G/∞ queue

Customers arrive according to a homogeneous Poisson process of rate $\lambda>0$. Each starts service immediately and stays for a time with the law of a nonnegative random variable $B$, with $E[B]<\infty$. The service marks are i.i.d., and the whole sequence is independent of the arrival process. An arrival at $u$ with mark $b$ is present during $[u,u+b)$; a zero service time never contributes to occupancy.

Start the queue empty at time $0$, and write $L(t)$ for the number present at $t$. For each $t\ge 0$ its law is Poisson:

$$
 P(L(t)=n)=e^{-m(t)}\frac{m(t)^n}{n!},\qquad
 m(t)=\lambda\int_0^t P(B>v)\,dv=\lambda E[\min(B,t)],\qquad n=0,1,\ldots .
$$

A Poisson law of mean zero is the point mass at zero; in particular $L(0)=0$. The limiting and stationary **one-time** laws are both Poisson with mean $\rho=\lambda E[B]$, regardless of the shape of the service-time distribution.

## Counting arrivals by their marks

Fix $t>0$. Partition $(0,t]$ into intervals of lengths $d_1,\ldots,d_k$. Their counts are independent Poisson variables with means $\lambda d_j$. Dividing their joint mass at $(n_1,\ldots,n_k)$ by the Poisson mass of the total $n=\sum_j n_j$ gives

$$
 \frac{n!}{\prod_j n_j!}\prod_j(d_j/t)^{n_j}.
$$

These are the partition counts of $n$ independent uniform points in $(0,t]$. Such partitions determine the ordered arrival times: the $i$th is at most $x$ exactly when the count through $x$ is at least $i$. Thus conditional on $n$, the arrivals in time order have the law of the uniform order statistics, not that of independent times in that order. After an independent uniform relabeling they are i.i.d. uniform. Their corresponding marks are still i.i.d. with law $F$, the law of $B$: conditional on the times and the permutation, the reordered marks have the same product law.

Consequently, given $n$, the relabeled pairs have common product law $du/t\,F(db)$ and are independent. For any finite family of disjoint measurable sets $C_j\subseteq(0,t]\times[0,\infty)$, let $q_j$ be their probabilities under that law. The cell counts, including the remainder, are multinomial given $n$. Averaging their generating function over the Poisson total gives

$$
 E\!\left[\prod_j z_j^{N(C_j)}\right]
 =\exp\!\left(\lambda t\sum_j q_j(z_j-1)\right)
 =\prod_j \exp\!\left(\lambda t q_j(z_j-1)\right).
$$

Thus the counts are **jointly** independent Poisson variables of means $\lambda t q_j$. In particular, for disjoint measurable mark classes $D_j$, apply this to all rectangles $I_i\times D_j$ of a common interval partition. The increments are independent across both indices and have means $\lambda |I_i|P(B\in D_j)$. Any finite collection of observation times has such a refinement, so the class counting processes are independent Poisson processes with the indicated rates $\lambda P(B\in D_j)$ (their count evaluations generate their process sigma-fields). This is more than a Poisson law for each thinning separately.

## Counting the customers still present

At time $t$ the relevant set of pairs is $C_t=\{(u,b):0<u\le t,\ b>t-u\}$. It is Borel; its strict inequality excludes an arrival departing exactly at $t$, even when the service law has atoms. Its count is $L(t)$. Integrating its indicator against $\lambda\,du\,F(db)$ gives $m(t)$ above: the section at $u$ has probability $P(B>t-u)$, while the section at $b$ has length $\min(b,t)$. Tonelli's theorem applies to this nonnegative indicator for every service law.

For constant service $b$, this count is exactly the arrivals in $(\max(0,t-b),t]$, hence in $(t-b,t]$ for $t>b$. For finitely many service times $b_j$ of probabilities $p_j$, use that window in the $j$th class process. Its count is Poisson with mean $\lambda p_j\min(b_j,t)$; the class counts are independent even though their time windows overlap. For example, let $\lambda=4$ and let $0,1,3$ have probabilities $1/2,1/4,1/4$. Then $m(t)=\min(t,1)+\min(t,3)$, so the means at times $1,2,3$ are $2,3,4$. The counts at times 1 and 2 share the customers of service time 3 who arrive in $(0,1]$. This common count has mean and variance 1 and is independent of the two remaining counts, which are also independent of each other. Thus $\operatorname{Cov}(L(1),L(2))=1$, not zero.

## Limit and equilibrium

As $t\to\infty$, monotone convergence gives $m(t)\uparrow\rho$, so the displayed probabilities tend to $e^{-\rho}\rho^n/n!$ for each $n$. It is the **mean** that increases: a departure can decrease $L(t)$.

To see why the limit is also a stationary marginal, run the same marked Poisson arrivals on the whole real line. For $t\ge 0$, arrivals in $(-a,0]$ still present at $t$ have a Poisson count of mean $\lambda\int_t^{t+a}P(B>v)\,dv$, by the same calculation on this translated window. This count is independent of the marked arrivals after $0$. As $a\uparrow\infty$ the counts increase to the pre-$0$ survivor count. Its mean is $\rho-m(t)<\infty$, so it is finite almost surely. The integer counts therefore eventually equal their limit, whose probabilities are the limits of the Poisson probabilities, with mean $\rho-m(t)$. Adding the independent $L(t)$ gives a Poisson count of mean $\rho$. Translating all arrival times translates the occupancy path without changing its law, so this whole-line construction is stationary. Service entails no waiting: the stationary mean $\rho$ agrees with arrival rate times mean sojourn time, as in [Little's law](../littles-law/littles-law.md); that mean identity alone would not determine the law.

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md): arrival counts and their independent increments.

## Proof depends on

- [Mixed binomial process is a Poisson process](../../point-processes/poisson-point-processes/map-apply-pi.md): apply the disjoint-set count law on the product of arrival time and service mark; the generating function above gives the calculation.

## Expansion

The two steps to distinguish are joint splitting into independent service classes and the fixed-time count in the survival region $b>t-u$. The [single-class thinning law](../../point-processes/poisson-processes/thinning-2.md) alone does not assert joint independence. For the second step, [position-dependent thinning](../../point-processes/poisson-point-processes/thinning-with-position-dependent-retention.md) applies on $(0,t]$ with retention probability $P(B>t-u)$.

## Sources

- I. Adan and J. Resing, *Queueing Systems*, lecture notes, Eindhoven University of Technology, <https://www.win.tue.nl/~iadan/queueing.pdf>, Section 11.1, formula (11.1) and Examples 11.1.1–11.1.3.
- G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2017, Proposition 3.5 (mixed binomial construction).
