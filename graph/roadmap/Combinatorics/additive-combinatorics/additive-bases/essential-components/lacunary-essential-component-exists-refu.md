# No lacunary set is an essential component

It is not the case that some lacunary set is an essential component; here a set $A$ of natural
numbers is lacunary when it is the set of terms of a sequence $a_0, a_1, \dots$ of positive integers
with $a_{n+1} \ge c\, a_n$ for all $n$, for some $c > 1$, and a set $A$ of natural numbers is an
essential component when $\sigma((A \cup \{0\}) + (B \cup \{0\})) > \sigma(B)$ for every set $B$ of
natural numbers with $0 < \sigma(B) < 1$, where $\sigma$ is the Schnirelmann density, $\sigma(B) =
\inf_{n \ge 1} |B \cap \{1, \dots, n\}|/n$.

This refutes [Erdős Problem 37 (lacunary essential
components)](lacunary-essential-component-exists.md), the statement recorded as a proposition; per
Erdős Problems #37 (as read on 28 November 2026), the answer is no by Ruzsa (1987), who proved that
if $A$ is an essential component then there exists some constant $c > 0$ such that $|A \cap \{1,
\dots, N\}| \ge (\log N)^{1+c}$ for all large $N$.

## Sources

- T. F. Bloom, Erdős Problems, Problem #37, https://www.erdosproblems.com/37.
- I. Ruzsa, Essential components, Proc. London Math. Soc. (3) 54 (1987), 38–56.
