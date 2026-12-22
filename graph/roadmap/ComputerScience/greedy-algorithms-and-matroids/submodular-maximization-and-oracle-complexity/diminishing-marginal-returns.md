# Diminishing marginal returns characterize submodularity

Let $E$ be a set with decidable equality and let $f$ assign a real number to each finite
subset of $E$. The set $E$ itself need not be finite. The following two definitions of
submodularity are equivalent:

1. For all finite $A,B \subseteq E$,

    $$
    f(A \cup B) + f(A \cap B) \le f(A) + f(B).
    $$

2. For all finite $A \subseteq B \subseteq E$ and all $x \in E \setminus B$,

    $$
    f(B \cup \{x\}) - f(B) \le f(A \cup \{x\}) - f(A).
    $$

If $f$ satisfies these conditions and is monotone under inclusion, then for any finite
$A,B \subseteq E$, even if neither contains the other,

$$
f(B) - f(A) \le \sum_{x \in B \setminus A} \big(f(A \cup \{x\}) - f(A)\big).
$$

The sum is zero when $B \subseteq A$.

## Proof sketch

Apply the first inequality to $A \cup \{x\}$ and $B$ to get the second. Conversely, add the
elements of $B \setminus A$ in the same order to $A \cap B$ and to $A$, and sum the comparisons
of successive gains. For the bound on $f(B)-f(A)$, use $f(B) \le f(A \cup B)$ and bound each
gain along the chain from $A$ to $A \cup B$ by the gain from adding that element to $A$ alone.

## Sources

- For finite $E$: G. L. Nemhauser, L. A. Wolsey and M. L. Fisher, "An Analysis of Approximations for Maximizing Submodular Set Functions I", Mathematical Programming 14, 1978, §2, Proposition 2.1(i)–(ii) and the forward implication to Proposition 2.2(iv′) via (2.1) (not read; unverified).
