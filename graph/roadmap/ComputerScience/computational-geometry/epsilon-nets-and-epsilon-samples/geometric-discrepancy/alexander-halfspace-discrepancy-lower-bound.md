# Alexander's lower bound for halfspace discrepancy

For every fixed d at least 2 and every n there is an n-point set in d-space such that every 2-colouring has a halfspace with colour imbalance at least a constant times n to the power 1/2 − 1/(2d); some sets, such as collinear ones, have far smaller discrepancy.

**Theorem (Alexander, 1990).** For a finite set $X$ and a family $\mathcal{S}$ of subsets of $X$, write $\chi(S) = \sum_{x \in S} \chi(x)$ for $\chi : X \to \{-1, +1\}$; the *discrepancy* is $\mathrm{disc}(\mathcal{S}) = \min_{\chi} \max_{S \in \mathcal{S}} |\chi(S)|$, with the maximum over an empty family taken to be $0$ (this is the discrepancy of the incidence matrix whose rows are the sets). For a finite $X \subset \mathbb{R}^d$ let $\mathrm{disc}_{\mathcal{H}}(X)$ be the discrepancy of $\{X \cap h : h \text{ a closed halfspace}\}$ (on a finite set, open and closed halfspaces cut out the same subsets). For every integer $d \ge 2$ there is $c_d > 0$ such that for every integer $n \ge 1$ there exists $X \subset \mathbb{R}^d$ with $|X| = n$ and

$$
\mathrm{disc}_{\mathcal{H}}(X) \ge c_d \, n^{\frac12 - \frac{1}{2d}}.
$$

This is a worst-case statement: $\max_{|X| = n} \mathrm{disc}_{\mathcal{H}}(X) \ge c_d n^{1/2 - 1/(2d)}$. It fails for particular sets: if $n$ points lie on a line in order and are coloured alternately $+1, -1$, every closed halfspace meets them in the empty set, all of them, a prefix or a suffix, so $\mathrm{disc}_{\mathcal{H}} \le 1$. Every nonempty $X$ has $\mathrm{disc}_{\mathcal{H}}(X) \ge 1$ (cut off one vertex of its convex hull), which covers small $n$ by shrinking $c_d$.

## Expansion

Witnesses: for large $n$ take $n$ points of the cubic grid of side $\lceil n^{1/d} \rceil$ scaled into $[0, 1]^d$, so that distinct points are at distance at least $\lceil n^{1/d}\rceil^{-1}$. Fix a colouring $\chi$ and put $s = \chi(X)$. If $|s| \ge n/2$, a halfspace containing $X$ already gives $|s| \ge n/2$. Otherwise let $\nu = \sum_x w_x \delta_x$ with $w_x = \chi(x) - s/n$, so $\nu(\mathbb{R}^d) = 0$ and $|w_x| \ge 1/2$. For every closed halfspace $h$, $|\chi(X \cap h)| \ge |\nu(h)| - |s|$, and $|s|$ is itself attained, so $\max_h |\chi(X \cap h)| \ge \frac12 \sup_h |\nu(h)|$.

Integral geometry. Let $\mu$ be the motion-invariant measure on oriented hyperplanes normalized so that the hyperplanes separating $x$ and $y$ have measure $\|x - y\|$ (Crofton). Because $\nu$ has total mass zero, $\nu(h^+)^2 = -\nu(h^+)\nu(h^-)$, and integrating gives $\int \nu(h^+)^2 \, d\mu = -\frac12 \sum_{x, y} w_x w_y \|x - y\|$; hyperplanes missing the unit cube contribute $0$, and those meeting it have finite measure $M_d$. Alexander's estimate bounds the distance energy $-\sum_{x,y} w_x w_y \|x - y\|$ from below for finitely supported zero-mass measures; for the grid with $|w_x| \ge 1/2$ it is at least $c\, n \cdot n^{-1/d}$ (via the Fourier representation of the conditionally negative definite kernel $\|x - y\|$ and the minimum separation). Hence some halfspace has $\nu(h)^2 \ge c n^{1 - 1/d}/(2M_d)$, which gives the theorem.

Key unstated prerequisites needed before this node is ready for formalization:

- The Crofton formula and the motion-invariant measure on hyperplanes
- Conditional negative definiteness of Euclidean distance and its Fourier representation
- Alexander's lower estimate for the halfspace discrepancy of finitely supported signed measures of total mass zero

## Depends on

- [Discrepancy of a real matrix](../../../../Combinatorics/discrepancy-theory/koml-s-conjecture/discrepancy.md)

## Proof depends on

- [Discrepancy of a real matrix](../../../../Combinatorics/discrepancy-theory/koml-s-conjecture/discrepancy.md)

## Sources

- R. Alexander, "Geometric methods in the study of irregularities of distribution", *Combinatorica* 10(2) (1990), 115–136, [https://doi.org/10.1007/bf02123006](https://doi.org/10.1007/bf02123006) (main theorem: lower estimate for the open-halfspace discrepancy of finitely supported signed measures of total mass zero, and its application to point sets).
