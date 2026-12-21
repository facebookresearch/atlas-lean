# General multiple-winner transitions

Fix a binary gate network with $n\ge 1$ inputs and $m\ge 1$ state variables. Hold the input at $a\in\{0,1\}^n$. The **general multiple-winner relation** $R_a$ on $\{0,1\}^m$ gives the following successors of each state $b$.

- If $U(a,b)$, the set of unstable variables, is empty, the only successor is $b$ itself.
- Otherwise, choose any nonempty $K\subseteq U(a,b)$. The successor $c$ for this choice has $c_i=1-b_i$ for $s_i\in K$ and $c_i=b_i$ for $s_i\notin K$. These are all the successors. The choice may include every unstable variable, and all changes use the same starting state $b$.

For any initial state $q\in\{0,1\}^m$, the reachable set is $\{c:qR_a^*c\}$, where $R_a^*$ allows any finite number of steps, including zero.

## Depends on

- [Binary gate networks and unstable variables](binary-gate-networks.md)
- [Binary relation as a set of ordered pairs](../../../SetTheory/sets-functions-relations/binary-relations-as-sets-of-pairs/binary-relation.md)

## Proof depends on

None.

## Sources

- J. Brzozowski and M. Gheorghiu, [*Simulation of Gate Circuits in the Algebra of Transients*](https://plg.uwaterloo.ca/ftp/maveric/reports/All-reports/03_Tours_B_G.pdf), CIAA 2002, revised papers, LNCS 2608 (2003), §2 and §3, authors' PDF pp. 2–3: instability, the two cases of $R_a$ and reachability before Figure 3.
- T. R. Shiple, [*Formal Analysis of Synchronous Circuits*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1996/Archive/ERL-96-76.pdf), Berkeley dissertation (1996), §2.3.2, Definition 2.13, pp. 30–31: the same step rule in the circuit analysis. The definition above follows the conference paper.
