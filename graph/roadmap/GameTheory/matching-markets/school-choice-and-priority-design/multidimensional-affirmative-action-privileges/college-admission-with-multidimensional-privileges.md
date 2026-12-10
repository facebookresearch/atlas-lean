# College admission with multidimensional privileges

There are finite sets $S$ of students and $P$ of programs, and a number $k \ge 1$ of privileges; the source's model has $k = 3$ (public high school, minority, low income). Each program $p$ has a capacity $q_p$, and for each privilege vector $t \in \{0, 1\}^k$ it reserves a set $Q^t_p$ of $q^t_p$ seats for students claiming $t$. Each student $s$ has a grade $\theta_p(s)$ at every program $p$, with no two students sharing a grade at the same program, a vector $t_s \in \{0, 1\}^k$ of privileges she is eligible to claim, and a strict preference $\succ^*_s$ over $P$ and being unmatched $\varnothing$. Vectors are compared componentwise; $t' < t$ means $t' \le t$ and $t' \ne t$.

A *contract* $x = (s, p, t)$ is *valid* if $t \le t_s$; $x_S$, $x_P$ and $x_T$ are its student, program and claimed vector, and $X$ is the set of valid contracts. For $Y \subseteq X$, $Y_i$ is the set of its contracts involving the student or program $i$, $Y_t$ the set of those with vector $t$, $Y_{p,t} = Y_p \cap Y_t$, and $s(Y)$ the set of students with a contract in $Y$. An *allocation* is a set $Y \subseteq X$ with at most one contract per student and at most $q_p$ contracts per program. Student $s$ ranks her contracts by their programs, indifferent to the claimed vector: $(s, p, t) \succ_s (s, p', t')$ if and only if $p \succ^*_s p'$; $\varnothing$ also denotes the null contract. A *choice function* $C_p : 2^X \to 2^X$ picks $C_p(Y) \subseteq Y_p$ with at most $q_p$ contracts and at most one per student.

- $C_p$ is *privilege monotonic* if for every $Y$ and every student $s$ with no contract in $Y$, $(s, p, t_s) \notin C_p(Y \cup \{(s, p, t_s)\})$ implies $(s, p, t') \notin C_p(Y \cup \{(s, p, t')\})$ for every $t' \le t_s$.
- $C_p(Y)$ is *fair* if every $x \in Y_p \setminus C_p(Y)$ and $y \in C_p(Y)$ have $\theta_p(y_S) > \theta_p(x_S)$ or $x_T \not\ge y_T$; $C_p$ is fair if $C_p(Y)$ is fair for every $Y$. An allocation $Y$ is fair if for all $x, y \in Y$ with $y_P \succ^*_{x_S} x_P$, $\theta_{y_P}(y_S) > \theta_{y_P}(x_S)$ or $x_T \not\ge y_T$.
- $C_p$ *legalistically satisfies the affirmative action objectives* if $|C_p(Y) \cap Y_{p,t}| \ge \min\{q^t_p, |Y_{p,t}|\}$ for every $Y \subseteq X_p$ with at most one contract per student and every $t$, and satisfies them *in spirit* if

    $$\sum_{t' \ge t} |C_p(Y) \cap Y_{p,t'}| \ge \sum_{t' \ge t} \min\{q^{t'}_p, |Y_{p,t'}|\}$$

    for every $Y \subseteq X_p$ with at most one contract per student and every $t$. The page assumes that $Y \subseteq X_p$ contains at most one contract per student in these two conditions.

- $Y$ satisfies *weakly disadvantaged minorities* if for every program $p$ and vector $t$ with $|Y_{p,t}| > q^t_p$, the student with the $(q^t_p + 1)$-th highest grade at $p$ among $s(Y_{p,t})$ has a lower grade at $p$ than every student in $s(Y_{p,t'})$ for every $t' < t$.
- An allocation $Y$ is *stable* under the students' preferences and choice functions $(C_p)$ if every student weakly prefers her contract in $Y$ to the null contract, $C_p(Y) = Y_p$ for every program, and no contract $x \in X \setminus Y$ has $x \in C_{x_P}((Y \setminus Y_{x_S}) \cup \{x\})$ and $x \succ_{x_S} Y_{x_S}$.
- A *mechanism* lets each student report a preference over programs and a vector $t \le t_s$, and selects an allocation $\psi(\delta)$ for every report profile $\delta$; it is *incentive compatible* if no student $s$ and reports $\delta'$, $\delta_{-s}$ give $s$ a program she prefers under $\succ^*_s$ to the one she gets by reporting $(t_s, \succ^*_s)$.

In the source the individual-rationality clause of stability reads "$Y_s \succ_s \varnothing$"; with strict preference no student could be unmatched, so it is stated here with weak preference.

## Depends on

None: the model uses only finite sets, binary vectors and strict orders.

## Proof depends on

None: a definition has no proof.

## Sources

- Orhan Aygün and Inácio Bó, "College admission with multidimensional privileges: The Brazilian affirmative action case", American Economic Journal: Microeconomics (2021), Section III (model) and Definitions 1–7; read in the authors' accepted manuscript. <https://doi.org/10.1257/mic.20170364>
