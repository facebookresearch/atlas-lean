# Multidimensional privileges choice functions are privilege monotonic and fair towards students with no chosen contract

Every [multidimensional privileges choice function](multidimensional-privileges-choice-functions.md) $C^{MCF}_p$ is privilege monotonic. Moreover, for every $Y \subseteq X$, every $x \in Y_p$ whose student has no contract in $C^{MCF}_p(Y)$, and every $y \in C^{MCF}_p(Y)$, either $\theta_p(y_S) > \theta_p(x_S)$ or $x_T \not\ge y_T$. In particular $C^{MCF}_p(Y)$ is fair whenever $Y$ has at most one contract per student.

The source states fairness for every $Y$; this page states it for students none of whose contracts is chosen, the case its proof gives. Fairness for every $Y$ in the sense of the model page can fail when a student has several contracts in $Y$: with one reserved seat filled before one unreserved seat, a privileged student of higher grade offering contracts claiming the privilege and claiming nothing, and an unprivileged student of lower grade offering a contract claiming nothing, the reserved seat takes the first student's contract claiming the privilege and the unreserved seat the second student's contract, while the first student's rejected contract claiming nothing has the same vector and a higher grade.

## Depends on

- [Multidimensional privileges choice functions](multidimensional-privileges-choice-functions.md)

## Proof depends on

None beyond the statement prerequisites.

*Priority comparison.* Let $x = (s, p, t_x)$ and $x' = (s, p, t_{x'})$ with $t_{x'} \le t_x$, and let $w$ be a contract of another student. At every seat, if $x'$ ranks above $w$ then so does $x$. At a seat of $Q^t_p$: if $t_{x'} \ge t$, then $t_x \ge t$ too, both lie in the first class, where only the grade of $s$ matters against $w$, and both rank above every $w$ outside it. If $t_{x'} \not\ge t$, then $x'$ ranks above $w$ only when $w$ is outside the first class and $v(w_T) < v(t_{x'})$, or $w_T = t_{x'}$ and $s$ has the higher grade. Either $x$ is in the first class, above every such $w$, or $v(t_x) \ge v(t_{x'})$ with equality only when $t_x = t_{x'}$, so $x$ ranks above $w$ as well.

*Privilege monotonicity.* Let $s$ have no contract in $Y$, $x = (s, p, t_s)$ and $x' = (s, p, t')$ with $t' \le t_s$, and suppose $x' \in C^{MCF}_p(Y \cup \{x'\})$. Fill the seats in their order for $Y \cup \{x\}$ and for $Y \cup \{x'\}$. As long as neither $x$ nor $x'$ has been taken, the two runs have the same available contracts apart from $x$ and $x'$. At each seat, if the second run takes a contract of $Y$, that contract ranks above $x'$ and every other available contract, and the first run either takes the same contract or, by the comparison, takes $x$. If the second run takes $x'$, then $x'$ ranks above every available contract of $Y$, and so does $x$, which the first run then takes. Since the second run takes $x'$ at some seat, the first run takes $x$ at that seat or earlier, so $x \in C^{MCF}_p(Y \cup \{x\})$. This is the contrapositive of privilege monotonicity.

*Fairness.* Let $x \in Y_p$ have a student with no contract in $C^{MCF}_p(Y)$, so $x$ is available at every seat, and let $y \in C^{MCF}_p(Y)$ be taken at some seat. Then $y$ ranks above $x$ there. If $x_T \ge y_T$ and $\theta_p(x_S) > \theta_p(y_S)$, then $x$ ranks above $y$ at every seat: in the first class of $Q^t_p$ with $y$ by grade, or above $y$ when $y$ is outside it, by $v(x_T) \ge v(y_T)$ and the grade. So $\theta_p(y_S) > \theta_p(x_S)$ or $x_T \not\ge y_T$.

## Sources

- Orhan Aygün and Inácio Bó, "College admission with multidimensional privileges: The Brazilian affirmative action case", American Economic Journal: Microeconomics (2021), Theorem 1 (Section VI.A), its privilege monotonicity and fairness parts, and their proof (Appendix); read in the authors' accepted manuscript. <https://doi.org/10.1257/mic.20170364>
