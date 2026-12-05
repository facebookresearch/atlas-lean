# Filtrations and stopping times

Let $(\Omega,\mathcal A,P)$ be a probability space. A filtration on a **preordered** time set $I$ is a family of sub-$\sigma$-algebras $\mathcal F_i\subseteq\mathcal A$ such that $i\le j$ implies $\mathcal F_i\subseteq\mathcal F_j$. An $E$-valued process $X$ is adapted if $X_i:(\Omega,\mathcal F_i)\to E$ is measurable for each $i$. For normed-space values, strong adaptedness means strong measurability at each time. If $I$ is topological, progressive measurability asks that $(j,\omega)\mapsto X_j(\omega)$ on $\{j:j\le i\}\times\Omega$ be measurable for the product of the trace Borel $\sigma$-algebra and $\mathcal F_i$, for each $i$.

Adjoin a new greatest element $\infty$ to $I$. A time $\tau:\Omega\to I\cup\{\infty\}$ is a **stopping time** if $L_t(\tau):=\{\tau\le t\}\in\mathcal F_t$ for every $t\in I$. The information at $\tau$ is

$$\mathcal F_\tau=\{A\in\mathcal A:A\cap L_t(\tau)\in\mathcal F_t\text{ for every }t\in I\}.$$

This is a $\sigma$-algebra: it contains $\Omega$ because $\tau$ is a stopping time; intersection with $L_t(\tau)$ takes complements to complements relative to $L_t(\tau)$ and commutes with countable unions. At any nonterminal time $t$ of a linearly ordered index set, right-continuity means $\mathcal F_t=\mathcal F_{t+}:=\bigcap_{j>t}\mathcal F_j$. None of the arguments below needs a right limit.

## Constants, minima and maxima

A constant $c\in I\cup\{\infty\}$ is a stopping time even on a preorder: its $t$-sublevel is $\Omega$ if $c\le t$, and $\varnothing$ otherwise. If $I$ is **linearly ordered** and $\sigma,\tau$ are stopping times, then

$$L_t(\min(\sigma,\tau))=L_t(\sigma)\cup L_t(\tau),\qquad L_t(\max(\sigma,\tau))=L_t(\sigma)\cap L_t(\tau).$$

Both belong to $\mathcal F_t$. In particular the stopped process $X^\tau_t(\omega)=X_{\min(t,\tau(\omega))}(\omega)$ uses only coordinates in $I$, even when $\tau(\omega)=\infty$.

## First hits and a deterministic cap

Let $I$ be **countable and well-ordered**, for example $\mathbb N$. Let $u$ be adapted, let $s$ be measurable in its state space, and write $H_j=\{u_j\in s\}\in\mathcal F_j$. Starting at $n\in I$, let $T_n$ be the least $j\ge n$ at which a hit occurs, or $\infty$ if none occurs. For $t\in I$,

$$\{T_n\le t\}=\bigcup_{n\le j\le t}H_j\in\mathcal F_t.$$

Indeed a nonempty set of hits has a *least* element; a hit by $t$ is therefore equivalent to a first hit by $t$. Each event in the union belongs to $\mathcal F_t$, the union is countable, and it is empty for $t<n$. Countability alone does not make an infimum a hit: in nonnegative rational time the set $\{1/k:k=1,2,\ldots\}$ has infimum zero but no first element. Nor does the argument justify an uncountable union of measurable events.

Let $C_{n,m}$ be the least hit in the **closed** interval $[n,m]$, returning $m$ if the interval contains no hit. For $n\le m$, $C_{n,m}=\min(T_n,m)$ and $n\le C_{n,m}\le m$. Its sublevels show exactly where the cap matters:

$$\{C_{n,m}\le t\}=\begin{cases}
\varnothing,&t<n,\\
\displaystyle\bigcup_{n\le j\le t}H_j,&n\le t<m,\\
\Omega,&m\le t.
\end{cases}$$

A first hit at $m$ and no hit in $[n,m]$ both give $C_{n,m}=m$: this value means *no hit in* $[n,m)$, not necessarily a hit at $m$. If $n=m$, the time is constant whether or not $H_m$ occurs. If $m<n$, the interval is empty on every path, so the convention gives the constant $m$, **not** a time between $n$ and $m$. Thus the capped time is a stopping time in every case. The [first meeting time of the Snell envelope and its reward](../optimal-stopping-and-the-snell-envelope/is-stopping-time-snell-stopping-time-fro.md) is a finite-horizon example.

## Observing an adapted process at a countably valued time

Let $I$ be **any linear order**, let $X$ be adapted, and suppose the stopping time $\tau$ takes all its values in a countable subset $D\subseteq I$. For $i\in D$, linearity gives

$$A_i:=\{\tau=i\}=L_i(\tau)\setminus\bigcup_{j\in D,\ j<i}L_j(\tau)\in\mathcal F_i.$$

Indeed a value strictly below $i$ is itself one of the indices in the union, and $\mathcal F_j\subseteq\mathcal F_i$ for each such $j$. There need be neither a predecessor of $i$ nor a countable set of *all* indices below $i$. On a mere preorder, distinct equivalent indices have the same lower-set tests, so these tests need not distinguish their fibers.

Define $X_\tau(\omega)=X_{\tau(\omega)}(\omega)$. For a measurable set $B\subseteq E$ let $Q_i=A_i\cap X_i^{-1}(B)$. Adaptedness gives $Q_i\in\mathcal F_i$. The two tests in the definition of $\mathcal F_\tau$ now follow separately:

$$\{X_\tau\in B\}=\bigcup_{i\in D}Q_i\in\mathcal A,\qquad
\{X_\tau\in B\}\cap L_t(\tau)=\bigcup_{i\in D,\ i\le t}Q_i\in\mathcal F_t.$$

Thus $X_\tau$ is $\mathcal F_\tau$-measurable. Only coordinates $X_i$ for $i\in D$ occur.

## Absorption in a discrete chain

Let $Y_0,Y_1,\ldots$ take values in $\{0,\ldots,M\}$ with its discrete $\sigma$-algebra, and put $\mathcal F^Y_t=\sigma(Y_0,\ldots,Y_t)$. The first visit $T$ to $\{0,M\}$ (equal to $\infty$ if there is no visit) satisfies

$$\{T\le t\}=\bigcup_{j=0}^{t}\bigl(\{Y_j=0\}\cup\{Y_j=M\}\bigr)\in\mathcal F^Y_t.$$

Only the observed coordinates $Y_0,\ldots,Y_t$ occur. For a Markov chain with absorbing endpoints, $T$ is its absorption time; neither the Markov property nor eventual absorption is needed for the stopping-time assertion.

## Depends on

- [σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)

## Expansion

A source-by-source expansion should locate the filtration and stopping-time definitions in Chapter 1 of Karatzas and Shreve. Which time orders does the cited edition use for first hits and for stopped values at times with countably many values? What convention does it use for a missed hit at a cap? If a stopping time can be infinite, does the text consider the stopped value only on the event that the time belongs to $I$? The event proofs above use the stated order hypotheses and an index-valued time for the stopped value; they do not attribute these conventions to the book.

## Sources

- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer, 1991, <https://link.springer.com/book/10.1007/978-1-4612-0949-2>, Ch. 1, filtrations and stopping times.
