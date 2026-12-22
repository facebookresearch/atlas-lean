# The choosing sequence as a program

Let agent $i$ value each good $g$ of a finite set $M$
of $m$ goods at a real number $v_i(g)$, and let $A'$ be an allocation of the goods
$0, \dots, m - 1$ of the ordered instance. The program runs the $m$ rounds of the choosing sequence
of $A'$: in round $k$, the agent $A'(k)$ goes through the goods of $M$ not yet taken, in a listing
that depends only on which goods these are, comparing the value to her of each with that of the
best one so far, and takes the first good of greatest value. It returns the allocation that gives
every good to the agent who took it. Its cost counts one unit for each comparison of two values.

## Sources

- introduced here, for the picking protocol of the proof of Proposition 14 of S. Bouveret and M. Lemaître, *Characterizing conflicts in fair division of indivisible goods using a scale of criteria*, Autonomous Agents and Multi-Agent Systems 30(2) (2016), 259–290 (numbering of the authors' manuscript, the version read), and the choosing sequence of the proof of Proposition 8 of U. Feige, A. Sapir and L. Tauber, *A tight negative example for MMS fair allocations*, Web and Internet Economics (WINE 2021), Lecture Notes in Computer Science, Springer, 2022, 355–372 (numbering of arXiv:2104.04977v2, the version read), which are stated there for nonnegative weights, with ties broken arbitrarily, and with no cost.
