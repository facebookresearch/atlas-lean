# Product formula for the action law of a bandit policy

Fix a number of arms $k \ge 0$, a horizon $n \ge 0$ and a real reward table $x = (x_{t,i}) \in \mathbb{R}^{n \times k}$. A
randomized policy $\pi$ is given by a probability vector $\pi_t(\cdot \mid h)$ on $\{1, \dots, k\}$ for each round $t$ and
each history $h = (a_1, r_1, \dots, a_{t-1}, r_{t-1})$ of past arms and observed rewards, with no measurability condition:
on a fixed table only finitely many histories occur. For $k = 0$ there is no probability vector on the empty set, so no
policy exists and the statement below is vacuous. For $a = (a_1, \dots, a_n) \in \{1, \dots, k\}^n$ let

$$p_{\pi, x}(a) = \prod_{t=1}^{n} \pi_t\bigl(a_t \mid a_1, x_{1,a_1}, \dots, a_{t-1}, x_{t-1,a_{t-1}}\bigr).$$

Then $p_{\pi, x}$ is the [action law](../oblivious-adversarial-bandit-model/action-law.md) of $\pi$ on $x$, as a function with
values in $[0, \infty]$. In particular its values sum to $1$, so it is a probability distribution on $\{1, \dots, k\}^n$.
For every $m \le n$, the marginal of the action law on the first $m$ arms is the action law of $\pi$ on the first $m$
rounds of $x$, and it gives $(a_1, \dots, a_m)$ the same product taken over $t \le m$. The setting of the source
(Section 11.1: $k > 1$ arms and rewards in $[0, 1]$) is a special case: a policy of the source, defined on histories with
rewards in $[0, 1]$, extends to all real histories in any way, and on a table with entries in $[0, 1]$ only such histories
occur, so nothing changes.

## Proof

For $n = 0$ the action law is the point mass at the empty sequence and the product is empty. The action law of $n$ rounds
draws $(a_1, \dots, a_{n-1})$ from the action law of the first $n - 1$ rounds and then $a_n$ from $\pi_n(\cdot \mid h)$ at
their history $h$, which multiplies the mass of $(a_1, \dots, a_{n-1})$ by the last factor; induction on $n$ gives
$p_{\pi, x}$. Summing the last factor over $a_n$ gives $1$, since $\pi_n(\cdot \mid h)$ is a probability vector for the
history $h$ determined by $a_1, \dots, a_{n-1}$ and $x$; this proves the marginal statement for $m = n - 1$, and
induction on $n - m$ gives it for every $m$, with total mass $1$ at $m = 0$.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), §11.1 (oblivious adversarial bandits and regret), the display at the start of §11.2 ($P_{ti} = \mathbb{P}(A_t = i \mid A_1, X_1, \dots, A_{t-1}, X_{t-1})$, the conditional law of the arm played in round $t$ given the history) and Theorem 3.3 (Ionescu–Tulcea: the law of the first $n$ coordinates is the product $K_1 \otimes \dots \otimes K_n$ of the kernels). <https://tor-lattimore.com/downloads/book/book.pdf>
