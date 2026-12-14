# Buchbinder–Feldman–Naor–Schwartz double greedy

Buchbinder, Feldman, Naor and Schwartz showed that a randomized double greedy algorithm, which scans the elements once while growing one set and shrinking another, achieves expected value at least half the maximum of any nonnegative submodular function using a linear number of value queries.

**Theorem (Buchbinder, Feldman, Naor and Schwartz, 2015).** Let $N$ be a finite set with $n = |N|$ elements and let $f \colon 2^{N} \to \mathbb{R}_{\ge 0}$ be submodular, that is $f(A \cup B) + f(A \cap B) \le f(A) + f(B)$ for all $A, B \subseteq N$; $f$ need not be monotone and is accessed through a value oracle returning $f(S)$ for a queried $S$. Put $\mathrm{OPT} = \max_{S \subseteq N} f(S)$. There is a randomized algorithm (randomized double greedy) that makes at most $4n$ oracle queries (each to a set differing by one element from a set maintained by the algorithm, which is updated in place, so that maintaining the sets costs $O(1)$ per step) and $O(n)$ further arithmetic operations, comparisons and random choices with real-valued probabilities, and outputs a set $S \subseteq N$ with

$$
\mathbb{E}[f(S)] \ge \tfrac{1}{2}\,\mathrm{OPT} .
$$

There is also a deterministic algorithm with the same resource bounds whose output satisfies $f(S) \ge \frac{1}{3}\,\mathrm{OPT}$.

## Expansion

Order $N$ as $u_1, \dots, u_n$ and start with $X_0 = \emptyset$, $Y_0 = N$. In step $i$ compute $a_i = f(X_{i-1} \cup \{u_i\}) - f(X_{i-1})$ and $b_i = f(Y_{i-1} \setminus \{u_i\}) - f(Y_{i-1})$; submodularity gives $a_i + b_i \ge 0$. With $a_i' = \max(a_i, 0)$ and $b_i' = \max(b_i, 0)$, add $u_i$ to $X$ with probability $a_i'/(a_i' + b_i')$ (probability $1$ if both are $0$) and otherwise remove it from $Y$; after $n$ steps $X_n = Y_n$ is the output. The deterministic version adds $u_i$ exactly when $a_i \ge b_i$. The analysis fixes a maximizing set $O \subseteq N$, so that $\mathrm{OPT} = f(O)$, and tracks the sets $O_i = (O \cup X_i) \cap Y_i$, which equal $O$ at $i = 0$ and the output at $i = n$; it shows that each step satisfies $\mathbb{E}[f(O_{i-1}) - f(O_i)] \le \frac{1}{2}\mathbb{E}[f(X_i) - f(X_{i-1}) + f(Y_i) - f(Y_{i-1})]$ (with factor $1$ instead of $\frac{1}{2}$ in the deterministic case); summing telescopes to the bounds, using $f(X_0) + f(Y_0) \ge 0$. The factor $\frac{1}{2}$ matches the query lower bound of Feige, Mirrokni and Vondrák for this problem.

A formalization needs submodularity in its marginal form, the invariant on $O_i$, the one-step inequality (a short case analysis using $a_i' b_i' \le \frac{1}{4}(a_i' + b_i')^{2}$-type estimates), and the telescoping sum over the steps.

Key unstated prerequisites needed before this node is ready for formalization:

- Diminishing marginal returns: $f(B \cup \{x\}) - f(B) \le f(A \cup \{x\}) - f(A)$ for $A \subseteq B$ and $x \notin B$, giving $a_i + b_i \ge 0$.
- Value-oracle model: the algorithm accesses $f$ only by queries, and its resource count includes the queries.
- One-step lemma bounding the expected loss $f(O_{i-1}) - f(O_i)$ by half the expected gain of $f(X) + f(Y)$, for a fixed maximizing set $O$.
- Linearity of expectation over the sequence of dependent random choices (telescoping the one-step bounds).

## Depends on

- [Value and independence oracle models](value-and-independence-oracle-models.md)
- [Diminishing marginal returns characterize submodularity](diminishing-marginal-returns.md)

## Proof depends on

- [Value and independence oracle models](value-and-independence-oracle-models.md)
- [Diminishing marginal returns characterize submodularity](diminishing-marginal-returns.md)

## Sources

- N. Buchbinder, M. Feldman, J. Naor and R. Schwartz, "A tight linear time (1/2)-approximation for unconstrained submodular maximization", SIAM Journal on Computing 44(5) (2015), 1384–1402, [https://doi.org/10.1137/130929205](https://doi.org/10.1137/130929205) (main theorems for the randomized $\frac{1}{2}$-approximation and the deterministic $\frac{1}{3}$-approximation, stated in Section 1, with the analyses via the sets $(O \cup X_i) \cap Y_i$ in the body).
