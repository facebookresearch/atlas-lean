# From a propagator decomposition to its checker

Let $P$ be a propagator for a finite-domain constraint. Its induced checker $f$ returns $0$ on a domain $D$ exactly when $P(D)=\varnothing$. Suppose $F$ is a 3-CNF decomposition of $P$: on the direct encoding of $D$, unit propagation on $F$ prunes as $P$ does and produces the empty clause on failure. There is a polynomial-time construction of a CNF decomposition of $f$ of size $O(|F|)$, where $|F|$ counts literal occurrences. Unit propagation on the new formula neither forces an input nor produces the empty clause; it forces its output $z$ false exactly on failure.

## Depends on

- [CNF decompositions of propagators and consistency checkers](../cnf-decomposition-of-a-propagator.md)

## Proof depends on

None.

## Proof sketch

Suppose every clause of $F$ is nonempty. For each variable $p$ use two fresh flags $p_t,p_f$ to record its two possible forced values. The implications $p\to p_t$ and $\neg p\to p_f$ record initial assignments. Simulate each possible unit inference on these flags. For example, the clause $p\lor q\lor\neg r$ gives the three implications

$$
p_f\land q_f\to r_f,\qquad p_f\land r_t\to q_t,\qquad q_f\land r_t\to p_t.
$$

The flags for opposite polarities are different variables: forcing both no longer causes a contradiction in the copy. Instead, $p_t\land p_f\to\neg z$ reports it. The construction uses a constant number of clauses per variable and per clause of width at most three. The authors cite Garey and Johnson, §3.1.1, for splitting longer clauses with fresh variables at constant-factor cost without hindering unit propagation.

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska and T. Walsh, [“Circuit Complexity and Decompositions of Global Constraints”](https://www.ijcai.org/proceedings/2009/0076.pdf), *IJCAI 2009*, pp. 412–418, §3, Theorem 1, forward direction, equations (3)–(5) and footnote 2, p. 414.
