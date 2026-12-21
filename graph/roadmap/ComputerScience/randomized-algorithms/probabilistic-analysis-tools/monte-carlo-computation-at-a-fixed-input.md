# Monte Carlo computation at a fixed input

Fix an input whose correct answer is $a \in \{\mathrm{true}, \mathrm{false}\}$. A randomized decision procedure on this input is modelled as a tree $T$ that assigns to each finite list of coin flips either "still running" or an answer in $\{\mathrm{true}, \mathrm{false}\}$; once $T$ has answered on a list, it gives the same answer on every extension of that list. $T$ reads a stream of independent fair coin flips, one at each clock step, whether or not it uses the flip; its *stopping time* on a stream is the least $n$ such that $T$ has answered on the first $n$ flips, or $\infty$ if there is none. For a clock budget $k \in \mathbb N$ and an error bound $\delta \in [0, \infty]$, $T$ is *Monte Carlo* for $a$ with budget $k$ and error $\delta$ if its stopping time is at most $k$ on every stream of flips, and the probability, over a stream of independent fair flips, that the evaluation of $T$ on the first $k$ flips is not the answer $a$ is at most $\delta$.

## Related topics

- [Las Vegas and Monte Carlo algorithms](las-vegas-and-monte-carlo-algorithms-in-machine-models.md)
- [Las Vegas computation at a fixed input](las-vegas-and-monte-carlo-algorithms.md)

## Sources

- G. Valiant and M. Wootters, *CS265/CME309: Randomized Algorithms and Probabilistic Analysis*, Lecture 1 "Computational models, and the Schwartz–Zippel randomized polynomial identity test", Stanford University, <https://web.stanford.edu/class/archive/cs/cs265/cs265.1224/Lectures/Lecture1/l1.pdf>, Section 2: Definition 2.1 (randomized algorithms as machines with random bits), the Monte Carlo class (bounded running time, possibly wrong answers), and Question 1 on converting between the two classes.
