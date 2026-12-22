# Online arborally satisfying algorithms

Fix a number of keys $n$ and an access sequence $X=(x_1,\dots,x_m)$ with keys $x_i\in\{0,\dots,n-1\}$. Its point set $P(X)\subseteq\mathbb{R}^2$ consists of the points $(x_i+1,\,i)$ for $i=1,\dots,m$ (keys and times shifted to start at $1$), and $P_{\le t}(X)$ is the set of its points with time at most $t$. A finite set $Y\subseteq\mathbb{R}^2$ is *arborally satisfied* when every two of its points that differ in both coordinates have a third point of $Y$ in their closed axis-parallel rectangle.

An *online arborally satisfying algorithm* is a step function $f$ that assigns, for every $n$ and every access prefix $(x_1,\dots,x_s)$, a finite set $f(x_1,\dots,x_s)\subseteq\mathbb{R}^2$ of points in row $s$ (each has time coordinate $s$ and an arbitrary real key coordinate), such that for every access sequence $X$ of length $m$ and every $1\le t\le m$ the set

$$
P_{\le t}(X)\cup\bigcup_{s=1}^{t} f(x_1,\dots,x_s)
$$

is arborally satisfied. Its cost on $X$ is the number of points it adds, the number of points of $\bigcup_{s=1}^{m} f(x_1,\dots,x_s)$.

## Sources

- Erik D. Demaine, Dion Harmon, John Iacono, Daniel Kane, Mihai Pătraşcu, "The Geometry of Binary Search Trees", SODA (2009).
