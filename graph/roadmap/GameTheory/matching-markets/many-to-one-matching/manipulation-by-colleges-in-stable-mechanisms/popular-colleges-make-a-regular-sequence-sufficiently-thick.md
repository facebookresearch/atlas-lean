# Popular colleges make a regular sequence sufficiently thick

Let $(\tilde\Gamma^n)$ be a [regular sequence of random markets](random-markets-and-regular-sequences.md), with list length $k$ and quota bound $\bar q$. In each market index the colleges $1, \dots, n$ in order of decreasing popularity, so that $p^n_1 \ge p^n_2 \ge \dots \ge p^n_n$, and write $[x]$ for the largest integer not exceeding $x$. Suppose that one of the following holds:

1. *a nonvanishing proportion of popular colleges*: there are $T \in \mathbb R$ and $a \in (0, 1)$ with $p^n_1 / p^n_{[an]} \le T$ for all large $n$;
2. there are $T \in \mathbb R$ and $\gamma > 8\bar q k$ with $p^n_1 / p^n_{[\gamma n / \ln n]} \le T$ for all large $n$.

Then the sequence is [sufficiently thick](sufficiently-thick-sequences-of-random-markets.md): $\mathbb E[Y_T(n)] \to \infty$ as $n \to \infty$.

The source states this for "a sufficiently large constant" $\gamma$, and its proof uses $\gamma > 8\bar q k$. The argument below is derived here.

## Depends on

- [Random markets and regular sequences](random-markets-and-regular-sequences.md)
- [Sufficiently thick sequences of random markets](sufficiently-thick-sequences-of-random-markets.md)

## Proof depends on

None beyond the statement prerequisites.

*Colleges nobody lists.* Fix $n > k$, let $Q^n = p^n_1 + \dots + p^n_k < 1$, and let $c' > 2k$. Each student's list is made of $k$ successive choices, and at most $\bar q n k$ choices are made in all. Given the earlier choices, a choice is $c'$ with probability $p^n_{c'}$ divided by one minus the total probability of the colleges already chosen. That total is at most $Q^n$, so the probability is at most $p^n_{c'}/(1 - Q^n)$. The colleges $k + 1, \dots, c'$ each have probability at least $p^n_{c'}$ and total at most $1 - Q^n$, so $p^n_{c'} \le (1 - Q^n)/(c' - k)$. Hence the probability that no student lists $c'$ is at least

$$\Bigl(1 - \frac{1}{c' - k}\Bigr)^{\bar q n k} \ge e^{-2\bar q n k/(c' - k)} \ge e^{-4\bar q n k / c'},$$

using $1 - x \ge e^{-2x}$ for $x \in [0, 1/2]$ (here $c' - k \ge k + 1 \ge 2$) and $c' - k > c'/2$.

*Counting.* For an integer $c > 4k$, let $W_c$ be the set of colleges $c' \le c$ that no student lists. The at least $c/2$ colleges $c'$ with $c/2 \le c' \le c$ all exceed $2k$, and each has $4/c' \le 8/c$. So

$$\mathbb E\,|W_c| \ge \frac c2\, e^{-8\bar q n k / c}.$$

*Inclusion.* If $c' \le c$ and $p^n_1 / p^n_c \le T$, then

$$\max_{c''} p^n_{c''} / p^n_{c'} = p^n_1 / p^n_{c'} \le p^n_1/p^n_c \le T.$$

A college that nobody lists has $0 < q_{c'}$ potential applicants. So $W_c \subseteq V_T(n)$ whenever $p^n_1 / p^n_c \le T$, and then $\mathbb E[Y_T(n)] \ge \mathbb E\,|W_c|$.

*Case 1.* Take $c = [an]$, which exceeds $4k$ for large $n$. Since $8\bar q n k/[an] \to 8\bar q k / a$, the bound $([an]/2)\, e^{-8\bar q n k/[an]}$ tends to infinity.

*Case 2.* Take $c = [\gamma n / \ln n]$ and fix $\gamma'$ with $8\bar q k < \gamma' < \gamma$. For large $n$, $c \ge \gamma' n / \ln n$ and $c > 4k$, so $8\bar q n k / c \le (8\bar q k/\gamma') \ln n$ and

$$\mathbb E[Y_T(n)] \ge \frac{\gamma' n}{2 \ln n}\, n^{-8\bar q k/\gamma'} = \frac{\gamma'}{2}\cdot\frac{n^{1 - 8\bar q k/\gamma'}}{\ln n} \to \infty.$$

## Sources

- Fuhito Kojima and Parag A. Pathak, "Incentives and stability in large two-sided matching markets", American Economic Review 99 (2009), 608–627, online Appendix A.3, Examples 4 and 5 and Proposition 1, and Appendix B.4.1; read in the published article as posted by MIT Economics and its online appendix on the American Economic Association site. <https://doi.org/10.1257/aer.99.3.608>
