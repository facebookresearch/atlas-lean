# Backward exclusion of outer graph contact

**Lemma (Teschl, §7.2, p. 219, finite-limit case after (7.31)).** Consider $x'=y-f(x)$, $y'=-x$ with odd $C^1$ damping $f$, negative on $(0,\alpha)$, with $f(\beta)=0$, positive on $(\beta,\infty)$, and $\liminf_{x\to\infty}f(x)>0$, where $0<\alpha\le\beta$. For sufficiently large $h$, let $b(h)<0$ be the second ordinate at $x=\beta$ on the right-half-plane excursion from $(0,h)$. If $b(h)$ has a finite limit $b_*$ as $h\to\infty$, the trajectory through $(\beta,b)$ for $b\le b_*$ stays strictly below $y=f(x)$ throughout its backward interval of existence.

## Depends on

- [Two crossings of the outer section](two-crossings-of-the-outer-section.md)

## Proof depends on

- [Finite axis hits of a right-half-plane excursion](finite-axis-hits-of-a-right-half-plane-excursion.md)

## Proof

Strict decrease gives $b(h)>b_*$ at every height with two crossings, so $b_*<0$. Starting from $(\beta,b)$, the abscissa increases backward as long as the trajectory stays below the graph. A first backward contact would therefore occur at an abscissa greater than $\beta$. From that contact, Lemma 7.7 gives a finite backward hit of the positive vertical axis, say at $(0,h)$. In forward time this is an excursion turning to the right of $x=\beta$ whose second crossing has ordinate $b$. That would give $b=b(h)>b_*$, contrary to $b\le b_*$.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=230), author's preliminary version for AMS Graduate Studies in Mathematics 140, §7.2, Lemma 7.7, p. 217, and the finite limiting ordinate argument immediately after (7.31), p. 219.
