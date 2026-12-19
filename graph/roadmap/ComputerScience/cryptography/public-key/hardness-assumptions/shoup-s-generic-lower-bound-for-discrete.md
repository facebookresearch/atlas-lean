# Shoup's generic lower bound for discrete logarithms

In the *generic group model*, a cyclic group $G = \langle g \rangle$ of order $N\ge2$ is accessed only through a [black box](black-box.md) $B$ that represents each element by an identification string $\mathrm{id}(h) \in \{0,1\}^n$, using a uniformly random injective map $\mathrm{id}:G\to\{0,1\}^n$, assuming that at least one such injection exists. It answers the [queries](query.md) identity, inverse of a string and composition of two strings, with no answer on strings outside the image of $\mathrm{id}$. A *generic algorithm* is an [adaptive program](program.md) that knows $N$ and starts with the two input labels. It may compute arbitrarily on labels and oracle replies, but it has no other access to the group elements. The encoding, the secret exponent and the coins $\tau$ are independent, with an arbitrary probability law for the coins.

**Finite bound.** Let $p$ be the largest prime divisor of $N$ and assume $n\le C\lceil\log_2 N\rceil$ for an integer $C\ge0$. A randomized algorithm $A$ receives $\mathrm{id}(g)$ and $\mathrm{id}(g^x)$ with $x$ uniform in $\mathbb Z/N\mathbb Z$. Suppose its nonnegative query budget $q$ satisfies $q\le m-4\lceil\log_2 N\rceil$ for an integer $m$, with this comparison in the integers. A negative right-hand side permits no program. [Success](success.md) in the [discrete-logarithm experiment](dlog-game.md) means that its output exponent equals $x$, since $g$ generates $G$. Then

$$\Pr_{x, \mathrm{id}, \tau}\left[A^B(N,\mathrm{id}(g),\mathrm{id}(g^x);\tau)=x\right] < \frac{m^2}{2p}.$$

**Family bound.** In a family indexed by $k\in\mathbb N$, assume $p_k\to\infty$ and $n_k=O(\lceil\log_2 N_k\rceil)$. If the success probabilities are eventually at least a fixed $\varepsilon>0$, then the query budgets satisfy $q_k=\Omega(\sqrt{p_k})$. This is a bound on the budget, not on every individual run.

## Sources

- A. V. Sutherland, *18.783 Elliptic Curves*, Lecture 11: generic algorithms for the discrete logarithm problem, MIT, 2013, <https://math.mit.edu/classes/18.783/2013/LectureNotes11.pdf>: Theorem 11.1 gives the strict finite bound in the model where queries use given or returned identifiers. Section 11.1 and Corollaries 11.3–11.5 discuss complexity at success above one half and prime order. The statement above allows arbitrary query words and extends the family clause to composite orders and any positive success threshold.
