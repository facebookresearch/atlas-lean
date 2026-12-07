# Strict necessity of the 3-term Grassmann–Plücker chirotope axiom

Flipping a single non-mutation sign in the rank-3 uniform alternating chirotope on six elements violates the 3-term Grassmann–Plücker relation and causes weak signed-circuit elimination to fail on the induced Cramer signed-circuit family, proving that the Grassmann–Plücker axiom is strictly necessary.

Let $E = \{1, 2, 3, 4, 5, 6\}$ and let $\chi \colon E^3 \to \{-1, 0, +1\}$ be the rank-3 alternating chirotope of the uniform alternating oriented matroid $C^{6,3}$, realized by six points on the moment curve $v_i = (1, i, i^2) \in \mathbb{R}^3$ ($i = 1, \dots, 6$), so that $\chi(i, j, k) = \operatorname{sgn}((j - i)(k - i)(k - j)) = +1$ for every increasing triple $1 \le i < j < k \le 6$. Define an alternating map $\chi' \colon E^3 \to \{-1, 0, +1\}$ by flipping a single non-mutation triple:

$$
\chi'(i, j, k) = \begin{cases} -1 & \text{if } (i, j, k) = (1, 3, 5), \\ +1 & \text{for all other } 1 \le i < j < k \le 6, \end{cases}
$$

extended alternatingly to all of $E^3$. Then $\chi'$ still satisfies (B0), (B1), and uniform rank-3 basis support $\binom{E}{3}$, but fails both the 3-term Grassmann–Plücker axiom and signed-circuit elimination.

**3-term Grassmann–Plücker violation.** Taking $z = 1$ and $(a, b, c, d) = (2, 3, 4, 5)$, the three Grassmann–Plücker products are

$$
\chi'(1, 2, 3)\,\chi'(1, 4, 5) = +1, \qquad -\chi'(1, 2, 4)\,\chi'(1, 3, 5) = -(+1)(-1) = +1, \qquad \chi'(1, 2, 5)\,\chi'(1, 3, 4) = +1.
$$

All three products equal $+1$ (none is $-1$), violating the 3-term Grassmann–Plücker axiom (five additional 3-term relations fail similarly, on $z = 1, (3, 4, 5, 6)$; $z = 3, (1, 2, 5, 6)$; $z = 3, (1, 4, 5, 6)$; $z = 5, (1, 2, 3, 4)$; and $z = 5, (1, 2, 3, 6)$).

**Failure of signed-circuit elimination.** Form the Cramer-induced signed-circuit family $\mathcal{C}(\chi')$ consisting of the $2\binom{6}{4} = 30$ sign vectors $\pm X_S$, one opposite pair on each 4-subset $S = \{s_1 < s_2 < s_3 < s_4\} \subseteq E$, defined by $X_S(s_k) = (-1)^{k-1} \chi'(S \setminus \{s_k\})$ for $k = 1, 2, 3, 4$ and $0$ off $S$. Explicitly:

- on $S_1 = \{1, 2, 3, 5\}$, $X_{S_1} = (+, +, +, 0, -, 0)$, so $X := -X_{S_1} = (-, -, -, 0, +, 0) \in \mathcal{C}(\chi')$;
- on $S_2 = \{1, 3, 5, 6\}$, $X_{S_2} = (+, 0, -, 0, +, +)$, so $Y := -X_{S_2} = (-, 0, +, 0, -, -) \in \mathcal{C}(\chi')$.

Now $X \neq -Y$ and $5 \in X^+ \cap Y^-$, while

$$
(X^+ \cup Y^+) \setminus \{5\} = \{3\} \qquad \text{and} \qquad (X^- \cup Y^-) \setminus \{5\} = \{1, 2, 3, 6\}.
$$

The unique 4-subset contained in $(\underline{X} \cup \underline{Y}) \setminus \{5\} = \{1, 2, 3, 6\}$ is $\{1, 2, 3, 6\}$ itself (containing no flipped triple), whose only two induced circuits in $\mathcal{C}(\chi')$ are $Z_1 = (+, -, +, 0, 0, -)$ and $Z_2 = (-, +, -, 0, 0, +)$. Both $Z_1^+ = \{1, 3\}$ and $Z_2^+ = \{2, 6\}$ have cardinality $2 > 1 = |\{3\}|$, so neither satisfies $Z^+ \subseteq (X^+ \cup Y^+) \setminus \{5\}$. Thus weak (and hence strong) signed-circuit elimination fails for $\mathcal{C}(\chi')$.

By contrast, flipping one of the six cyclic consecutive mutation triples (such as $\{1, 2, 3\}$) in $C^{6,3}$ preserves every 3-term Grassmann–Plücker relation and yields a valid oriented matroid, showing that the obstruction arises specifically from violating the Grassmann–Plücker sign condition rather than from flipping an arbitrary sign.

## Proof idea

Every value above is computed directly from the definition of $\chi'$: on $S_1 = (1, 2, 3, 5)$, the four omitted-element signs are $\chi'(2,3,5) = +1$, $-\chi'(1,3,5) = +1$, $\chi'(1,2,5) = +1$, and $-\chi'(1,2,3) = -1$; on $S_2 = (1, 3, 5, 6)$, they are $\chi'(3,5,6) = +1$, $-\chi'(1,5,6) = -1$, $\chi'(1,3,6) = +1$, and $-\chi'(1,3,5) = +1$; on $\{1, 2, 3, 6\}$, all four triples remain $+1$, giving $\pm(+, -, +, 0, 0, -)$. Comparing positive-set cardinalities $|Z_i^+| = 2 > 1 = |(X^+ \cup Y^+) \setminus \{5\}|$ rules out every candidate $Z \in \mathcal{C}(\chi')$ supported in $(\underline{X} \cup \underline{Y}) \setminus \{5\}$.

## Depends on

- [Chirotope and Grassmann–Plücker axioms](chirotope-and-grassmann-plucker-axioms.md)
- [Signed-circuit axioms for finite oriented matroids](signed-circuit-axioms.md)
- [Cryptomorphic equivalence of signed circuits and chirotopes](cryptomorphic-equivalence-circuits-and-chirotopes.md)

## Proof depends on

- [Chirotope and Grassmann–Plücker axioms](chirotope-and-grassmann-plucker-axioms.md)
- [Signed-circuit axioms for finite oriented matroids](signed-circuit-axioms.md)
- [Cryptomorphic equivalence of signed circuits and chirotopes](cryptomorphic-equivalence-circuits-and-chirotopes.md)

## Sources

- Anders Björner, Michel Las Vergnas, Bernd Sturmfels, Neil White, and Günter M. Ziegler, *Oriented Matroids*, 2nd ed., Encyclopedia of Mathematics and Its Applications 46, Cambridge University Press, 1999, §§3.5–3.6, Definition 3.5.3, Theorem 3.5.5, and §7.3 (mutations), <https://doi.org/10.1017/CBO9780511586507>.
- Andreas Dress and Walter Wenzel, "Grassmann–Plücker relations and matroids with coefficients", *Advances in Mathematics* 86(1) (1991), 68–110, §2, <https://doi.org/10.1016/0001-8708(91)90036-7>.
