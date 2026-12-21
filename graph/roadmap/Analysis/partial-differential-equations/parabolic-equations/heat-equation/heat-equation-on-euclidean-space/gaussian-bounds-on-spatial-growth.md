# Gaussian bounds on spatial growth

A real-valued function $h$ on $\mathbb R^n$ has **at most Gaussian growth** if there are finite constants $M,a\ge 0$ such that

$$
|h(x)|\le M\exp(a|x|^2)\qquad(x\in\mathbb R^n),
$$

where $|x|$ is the Euclidean norm. For a field $u(t,x)$ the bound is uniform on a time interval $I$ when the same $M,a$ work for every $t\in I$ and every $x$. A **one-sided Gaussian upper bound** on $I$ means instead that $u(t,x)\le M\exp(a|x|^2)$ there; no bound on $-u$ is required.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Power series of the exponential function](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, part 2](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego lecture notes, June 9, 2003, §45.1, hypothesis of Proposition 45.4, p. 952 (spatial data); §45.3, hypotheses of Theorems 45.18 and 45.20, pp. 959 and 961 (upper bound uniform in time).
