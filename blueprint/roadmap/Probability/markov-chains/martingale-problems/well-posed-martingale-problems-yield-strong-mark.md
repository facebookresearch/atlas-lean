# Well-posed martingale problems give strong Markov families

Let $E$ be a Polish space and $A$ a set of pairs of bounded measurable functions on $E$ with a countable bounded-pointwise core $\{(f_k,g_k)\}$ whose $f_k$ are bounded continuous, as in [the countable core lemma](countable-bounded-pointwise-graph-core-for-marti.md). Suppose that for every $x\in E$ the $(A,\delta_x)$ [martingale problem](martingale-problems-generic-definition.md) has exactly one solution law $\mathbb P_x$ on $C([0,\infty),E)$, and that $x\mapsto\mathbb P_x(\Gamma)$ is measurable for every Borel set $\Gamma$ of path space. Let $Y$ be the coordinate process with its natural filtration $(\mathcal F_t)$. Then $(\mathbb P_x)_{x\in E}$ is a strong Markov family: for every $x$, every $\mathbb P_x$-almost surely finite $(\mathcal F_t)$-stopping time $\tau$ and every Borel set $\Gamma$ of path space,

$$\mathbb P_x\bigl((Y_{\tau+t})_{t\ge0}\in\Gamma\bigm|\mathcal F_\tau\bigr)=\mathbb P_{Y_\tau}(\Gamma)\qquad\mathbb P_x\text{-a.s.}$$

## Depends on

- [Regular conditional laws of a martingale-problem solution at a stopping time](regular-conditional-laws-of-a-martingale-problem.md)
- [Martingale problems](martingale-problems-generic-definition.md)
- [A countable bounded-pointwise core of the graph suffices for a martingale problem](countable-bounded-pointwise-graph-core-for-marti.md)

## Proof depends on

- [Uniqueness for martingale problems by duality](uniqueness-of-martingale-problems-by-duality.md)

## Expansion

A full proof page must establish:

- **Make the stopped state and shifted path measurable.** Fix $x$ and an almost surely finite raw natural-filtration stopping time $\tau$. Define $Y_\tau$ and $Y_{\tau+\cdot}$ on $\{\tau<\infty\}$ and use a fixed state and its constant path on $\{\tau=\infty\}$. For each finite $r>0$, round $\tau\wedge r$ upwards on finite refining grids of $[0,r]$ that include $r$. The rounded times have $\mathcal F_r$-measurable level sets, and the corresponding finite collections of coordinate evaluations are $\mathcal F_r$-measurable. By path continuity their limit is $Y_{\tau\wedge r}$, which is therefore $\mathcal F_r$-measurable (at $r=0$ it is just $Y_0$). For Borel $B\subseteq E$, the event $\{Y_\tau\in B\}\cap\{\tau\le r\}$ equals $\{Y_{\tau\wedge r}\in B\}\cap\{\tau\le r\}$, so $Y_\tau$ is $\mathcal F_\tau$-measurable. No right-continuity of the raw filtration is used. The shift $(s,w)\mapsto w(s+\cdot)$ is jointly continuous for finite $s$ in the topology of local uniform convergence: on each compact time interval use uniform convergence on a larger interval and uniform continuity of the limiting path there. Thus the shifted path with the chosen value on $\{\tau=\infty\}$ is measurable. Its Polish path space admits a regular conditional law given $\mathcal F_\tau$.
- **Identify the conditional law and its version.** Apply the linked regular-conditional-law theorem with the actual countable bounded-pointwise core contained in $A$. For this fixed $x$ and $\tau$, off one $\mathbb P_x$-null set the conditional path law solves the $(A,\delta_{Y_\tau(\omega)})$ martingale problem. Uniqueness for that state identifies it with $\mathbb P_{Y_\tau(\omega)}$ as a probability measure, so the equality holds for all Borel path sets on the same full-measure event. This event is not asserted to be uniform over starting states or stopping times. The assumed measurability of $y\mapsto\mathbb P_y(\Gamma)$ and the $\mathcal F_\tau$-measurability of $Y_\tau$ make $\mathbb P_{Y_\tau}(\Gamma)$ a measurable version of the conditional probability. Kernel measurability is an input, not a consequence of uniqueness here.
- The application recovering the strong Markov property of the Wright–Fisher diffusion with selection from uniqueness of its martingale problem, without first constructing its semigroup.

## Sources

- D. W. Stroock and S. R. S. Varadhan, *Multidimensional Diffusion Processes*, Grundlehren 233, Springer (1979), <https://books.google.com/books?id=vKC1BwAAQBAJ> (strong Markov property from well-posedness).
- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://onlinelibrary.wiley.com/doi/book/10.1002/9780470316658>, Ch. 4.
