# Two standard region structures are sufficiently thick

Let $(\tilde\Gamma^n)$ be a regular sequence of [random markets with student regions](random-markets-with-student-regions.md), with list length $k$ and bound $\bar q$, whose distributions have one of the following forms.

1. *Two regions with opposite popularity.* $\bar R = 2$ and $C^n = \{1, \dots, n\}$, with $N_n = n(n+1)/2$ and

    $$p^n_c(1) = \frac{n - c + 1}{N_n}, \qquad p^n_c(2) = \frac{c}{N_n}.$$

2. *Within-region symmetry.* There are $\bar R \ge 2$ regions, each college $c$ is based in a region $r(c)$, and $\tilde p_m(r) > 0$ for all regions $m, r$, independent of $n$. With $\kappa^n_m$ the number of colleges of $C^n$ based in region $m$, the probabilities are

    $$p^n_c(r) = \frac{\tilde p_{r(c)}(r)}{\sum_m \tilde p_m(r)\, \kappa^n_m}.$$

Then the sequence is sufficiently thick.

## Depends on

- [Random markets with student regions](random-markets-with-student-regions.md)

## Proof depends on

None beyond the statement prerequisite.

*Colleges nobody lists.* Fix a college $c$ and a student $s$ of region $r$, and let $Q^n(r)$ be the total probability of the $k$ most likely colleges under $\mathcal D^n(r)$. Given her earlier choices, each of $s$'s $k$ choices is $c$ with probability at most $p^n_c(r)/(1 - Q^n(r))$. If $p^n_c(r)/(1 - Q^n(r)) \le \delta$ for every region, then, since students draw independently and there are at most $\bar q n$ of them, the probability that no student lists $c$ is at least $(1 - \delta)^{k\bar q n}$. Such a college has $0 < q_c$ potential applicants.

*Case 1.* Take $T = 4$. A college $c$ with $n/4 \le c \le 3n/4$ has popularity ratio $n/(n - c + 1) \le 4$ to college $1$ in region 1 and $n/c \le 4$ to college $n$ in region 2, and there are at least $n/2 - 1$ such colleges. In region 1 the colleges $1, \dots, c$ are at least as likely as $c$, and in region 2 the colleges $c, \dots, n$ are. So in each region at least $n/4$ colleges are at least as likely as $c$. For large $n$, $n/4 > 2k$, and the colleges from the $(k+1)$-th most likely down to $c$ have total probability at most $1 - Q^n(r)$. This gives

$$p^n_c(r) \le \frac{1 - Q^n(r)}{n/4 - k} \le \frac{8(1 - Q^n(r))}{n}.$$

Hence

$$\mathbb E[Y_4(n)] \ge \Bigl(\frac n2 - 1\Bigr)\Bigl(1 - \frac 8n\Bigr)^{k\bar q n} \to \infty,$$

because the second factor tends to $e^{-8k\bar q}$.

*Case 2.* For any colleges $c, c'$ and region $r$,

$$\frac{p^n_c(r)}{p^n_{c'}(r)} = \frac{\tilde p_{r(c)}(r)}{\tilde p_{r(c')}(r)}.$$

Let $T_0$ be the largest of the finitely many ratios $\tilde p_m(r)/\tilde p_{m'}(r)$, and take $T = T_0$, so that every college satisfies the popularity condition. Each of the $n - k$ colleges outside the $k$ most likely has probability at least $p^n_c(r)/T_0$, so $1 - Q^n(r) \ge (n - k)\, p^n_c(r)/T_0$, and for $n \ge 2k$

$$\frac{p^n_c(r)}{1 - Q^n(r)} \le \frac{T_0}{n - k} \le \frac{2T_0}{n}.$$

Hence

$$\mathbb E[Y_{T_0}(n)] \ge n\,(1 - 2T_0/n)^{k\bar q n} \to \infty,$$

because the second factor tends to $e^{-2k\bar q T_0}$.

## Sources

- Fuhito Kojima and Parag A. Pathak, "Incentives and stability in large two-sided matching markets", American Economic Review 99 (2009), 608–627, online Appendix A.5, Examples 6 and 7 and Proposition 2, and Appendix B.4.2; read in the published article as posted by MIT Economics and its online appendix on the American Economic Association site. <https://doi.org/10.1257/aer.99.3.608>
