# Symmetric pairwise requirements are skew-supermodular

Let $V$ be a finite set and let $r_{ab} \ge 0$ be integers with $r_{ab} = r_{ba}$ for all $a, b \in V$. Then the [pairwise connectivity requirement](pairwise-requirement.md) $f(S) = \max \{ r_{ab} : a \in S,\; b \notin S \}$, with $\max \emptyset = 0$, is [skew-supermodular](is-skew-supermodular.md): $f(\emptyset) = f(V) = 0$, and for all $A, B \subseteq V$ at least one of the following two inequalities holds:

$$
f(A) + f(B) \le f(A \cup B) + f(A \cap B), \qquad f(A) + f(B) \le f(A \setminus B) + f(B \setminus A).
$$

## Sources

- L. C. Lau, R. Ravi, and M. Singh, *Iterative Methods in Combinatorial Optimization*, Cambridge University Press, 2011, <https://doi.org/10.1017/CBO9780511977152>, Exercise 2.10 (not read; unverified)
- D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge University Press, 2011, numbering of the electronic edition on the authors' website, <https://www.designofapproxalgs.com/book.pdf>, §11.3, Lemma 11.20 (p. 298) (not read; unverified)
