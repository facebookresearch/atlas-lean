# One-interval survivor balance in a multistate life table

**Lemma (Ledent, §1, §1.1 equation (6′), §1.2, and §2.1 equations (13)–(14)).** Let $S=L\sqcup D$ be a finite state space with living states $L$ and a nonempty set of death labels $D$. Identifying all labels in $D$ gives the single death state in Ledent’s model and leaves the living-state probabilities unchanged. Consider a closed cohort of fixed radix $N\ge 0$, with no entry or exit over the interval and with deceased members still counted in $D$. For real ages $x\ge 0$ and $x+n$ with $n>0$, let $Z_x$ and $Z_{x+n}$ be $S$-valued random variables on the same probability space representing the state of a cohort member at those ages. Assume there is no return from death to a living state: $\Pr(Z_x=d, Z_{x+n}=j)=0$ for all $d\in D$ and $j\in L$.

For $i\in L$ and $t\in\{x,x+n\}$, define the life-table survivor count as the expected count $\ell_i(t)=N\Pr(Z_t=i)$, not a realized count. For $i,j\in L$, let $p_x(i,j)\in[0,1]$ be the transition probability to living state $j$ at age $x+n$ from state $i$ at age $x$, so that $\Pr(Z_x=i, Z_{x+n}=j)=\Pr(Z_x=i)p_x(i,j)$. Then for each $j\in L$,

$$
\ell_j(x+n)=\sum_{i\in L}\ell_i(x)p_x(i,j).
$$

## Sources

- J. Ledent, *An Improved Methodology for Constructing Increment-Decrement Life Tables from the Transition Perspective*, IIASA Working Paper WP-80-104, 1980, §1 (irreversibility of death), §1.1 (survivor counts at fixed ages via equation (6′)), §1.2 (application of equation (6)), and §2.1 (interpretation of the transition probabilities in equations (13)–(14)), <https://pure.iiasa.ac.at/id/eprint/1365/1/WP-80-104.pdf>.
