# Null distribution recursion and integral bounds for the rank product

**Setting.** $n$ molecules are profiled in $k$ independent (paired) experiments. Under the null hypothesis that a molecule is not differentially expressed, its rank $r_i$ in experiment $i$ is uniform on $\{1,\dots,n\}$, independently across experiments, and its **rank product** is $r_1r_2\cdots r_k$. Define

$$G_k(\rho) = \sum_{r_1=1}^n\cdots\sum_{r_k=1}^n \Theta\big(\rho - r_1r_2\cdots r_k\big), \qquad \Theta(x) = \mathbf 1[x \ge 0],$$

so that $G_k(\rho)/n^k$ is the null probability that the rank product is at most $\rho$ (the $p$-value of an observed rank product $\rho$). Then $G_k(\rho) = 0$ for $\rho < 1$ and $G_k(\rho) = n^k$ for $\rho \ge n^k$.

**Recursion.** Splitting off the first rank,

$$G_k(\rho) = \sum_{r_1=1}^n G_{k-1}(\rho/r_1) = G_{k-1}(\rho) + \sum_{r_1=2}^{\min(\rho,n)} G_{k-1}(\rho/r_1).$$

**Theorem (integral upper bound).** Let $\overline G_0(\rho) = G_0(\rho) = \Theta(\rho - 1)$ and, for $k \ge 1$, $\overline G_k(\rho) = 0$ for $\rho < 1$ and

$$\overline G_k(\rho) = \overline G_{k-1}(\rho) + \int_1^{\min(\rho,n)}\overline G_{k-1}(\rho/r)\,dr \qquad (\rho \ge 1).$$

Then for every $k \ge 0$ and $\rho \le n^k$,

$$G_k(\rho) \le \overline G_k(\rho).$$

## Remarks

The source states the theorem above as part of its Theorem 1, Eq (2), and takes the values $0$ for $\rho < 1$ as a constraint on its recursions (Methods, "Integral and piecewise recursion", after Eq (4), and Eq (5)). Its Theorem 1 also states a lower bound, Eq (3): with $\underline G_0(\rho) = \Theta(\rho - 1)$ and

$$\underline G_k(\rho) = \underline G_{k-1}\big(\max(1,\rho/n)\big) + \int_1^{\min(\rho,n)} \underline G_{k-1}(\rho/r)\,dr,$$

it states $\underline G_k(\rho) \le G_k(\rho)$ for every $k \ge 0$ and $\rho \le n^k$. The lower bound as stated fails, e.g. $n = 2$, $k = 2$, $\rho = 3$: the recursion gives $\underline G_2(3) = 5/2 + 3\log(4/3) > 3 = G_2(3)$.

## Expansion

$G_k$ is non-decreasing in $\rho$, so $r \mapsto G_{k-1}(\rho/r)$ is non-increasing, and the sum over $r_1 = 2,\dots,\min(\rho,n)$ is at most the integral of the same function over $[1,\min(\rho,n)]$; an induction on $k$, which shows the inequality for every $\rho$ (both sides vanish for $\rho < 1$, and $\overline G_{k-1}$ is non-decreasing, so $r \mapsto \overline G_{k-1}(\rho/r)$ is non-increasing too), carries it through the recursion. The upper bound gives conservative $p$-values that protect against false positives, and the source finds the geometric mean of the upper bound and of its lower recursion (3) an accurate (though not guaranteed) approximation. Unlike the gamma approximation, which overstates small $p$-values by orders of magnitude, and unlike exact enumeration or permutation, which become infeasible for large $\rho$ or tiny $p$, these recursions are uniformly fast.

## Sources

- T. Heskes, R. Eisinga, R. Breitling, "A fast algorithm for determining bounds and accurate approximate p-values of the rank product statistic for replicate experiments", BMC Bioinformatics 15 (2014) 367, Methods, Eq (1), Theorem 1 with Eqs (2) and (3) (proof in Additional file 1), and the constraint after Eq (4) and Eq (5), <https://doi.org/10.1186/s12859-014-0367-1>, PMCID PMC4245829.
