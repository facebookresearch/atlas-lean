
# A utility-improving consumption stream costs more

Let $u$ be increasing, smooth and strictly concave on $[0, \infty)$, let $\delta \in (0, 1)$ and $c \ge 0$, and let $(c_s)_{s \ge t}$ be a nonnegative sequence that differs from $c$ at some date. The page assumes $c > 0$ and that $(c_s)$ is bounded. If

$$\sum_{s \ge t} \delta^{s - t} u(c_s) \ge \sum_{s \ge t} \delta^{s - t} u(c), \qquad \text{then} \qquad \sum_{s \ge t} \delta^{s - t} c_s > \sum_{s \ge t} \delta^{s - t} c.$$

## Depends on

None: the statement is about a real function and sequences; it uses no other page of the graph.

## Proof depends on

The proof uses the tangent-line inequality for concave functions; it cites no outside theorem.

All sums converge absolutely, since the sequences are bounded and $u$ is continuous. Strict concavity gives $u(c_s) - u(c) \le u'(c)(c_s - c)$, strictly when $c_s \ne c$. Here $u'(c) > 0$, since $u$ is strictly increasing and concave. Multiplying by $\delta^{s - t}$ and summing,

$$u'(c) \sum_{s \ge t} \delta^{s - t} (c_s - c) > \sum_{s \ge t} \delta^{s - t} \bigl(u(c_s) - u(c)\bigr) \ge 0,$$

with strict inequality because the term at a date where $c_s \ne c$ is strict.

## Remarks

Mookherjee and Ray (2003), Appendix, Lemma 3 states: "Let $u$ be an increasing, smooth, strictly concave utility function on $\mathbb R_+$. Fix $c \ge 0$, and suppose that $\{c_s\}_{s=t}^\infty$ is a sequence of nonnegative numbers that differs from $c$ at some date $s \ge t$, such that $\sum_{s=t}^\infty \delta^{s-t} u(c_s) \ge \sum_{s=t}^\infty \delta^{s-t} u(c)$. Then $\sum_{s=t}^\infty \delta^{s-t} c_s > \sum_{s=t}^\infty \delta^{s-t} c$."

## Sources
- D. Mookherjee and D. Ray, "Persistent inequality", *Review of Economic Studies* 70(2):369–393, 2003, <https://doi.org/10.1111/1467-937X.00248> (version read: the typeset journal article): the Appendix, Lemma 3, used in the proof of Proposition 6. The boundedness of the sequence and the condition $c > 0$ are stated on this page.
