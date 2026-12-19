# Rational piecewise affine maps

**Definition (Poonen, §10.1, p. 17).** Let $n$ and $m$ be positive integers. A map $f\colon \mathbb{R}^n\to\mathbb{R}^m$ is *rational piecewise affine* if there is an integer $k\ge 1$ and a partition $\{U_1,\dots,U_k\}$ of $\mathbb{R}^n$ with the following properties for each $i\in\{1,\dots,k\}$:

- $U_i$ consists of the points satisfying a finite conjunction of strict or non-strict rational affine inequalities. Each inequality in the conjunction has the form $c^\top x+d<0$ or $c^\top x+d\le 0$, where $x\in\mathbb{R}^n$, $c\in\mathbb{Q}^n$, and $d\in\mathbb{Q}$.
- There are a matrix $A_i\in\mathbb{Q}^{m\times n}$ and a vector $b_i\in\mathbb{Q}^m$ such that $f(x)=A_i x+b_i$ for every $x\in U_i$.

## Sources

- Bjorn Poonen, *Undecidable problems: a sampler*, in: *Interpreting Gödel: Critical Essays* (J. Kennedy, ed.), Cambridge University Press, 2014, pp. 211–241, https://doi.org/10.1017/CBO9780511756306.015; arXiv:1204.0299v2, §10.1, p. 17, definitions preceding “Point goes to origin in finite time.”
