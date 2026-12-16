# Gaussian bounds on spatial growth

Let $h:\mathbb R^n\to\mathbb R$, let $u:\mathbb R\times\mathbb R^n\to\mathbb R$, and let $I\subseteq\mathbb R$ be any set of times; $|x|$ is the Euclidean norm.

- $h$ has **at most Gaussian growth** if there are real constants $M,a\ge 0$ with $|h(x)|\le M\exp(a|x|^2)$ for every $x\in\mathbb R^n$.
- $u$ has **Gaussian growth uniform on $I$** if there are real constants $M,a\ge 0$ with $|u(t,x)|\le M\exp(a|x|^2)$ for every $t\in I$ and every $x$.
- $u$ has a **one-sided Gaussian upper bound on $I$** if there are real constants $M,a\ge 0$ with $u(t,x)\le M\exp(a|x|^2)$ for every $t\in I$ and every $x$; no bound on $-u$ is required.

The three conditions may use different constants.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Power series of the exponential function](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, part 2](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego lecture notes, June 9, 2003, §45.1, hypothesis of Proposition 45.4, p. 952 (spatial data); §45.3, hypotheses of Theorems 45.18 and 45.20, pp. 959 and 961 (upper bound uniform in time).
