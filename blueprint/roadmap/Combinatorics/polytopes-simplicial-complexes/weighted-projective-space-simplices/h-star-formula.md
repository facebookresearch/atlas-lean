# The $h^*$ formula of a weight vector

For a list $q = (q_1, \dots, q_n)$ of natural
numbers, put $|q| = q_1 + \dots + q_n$ and define the weight statistic
$w(q,b) = b - \sum_{i=1}^n \lfloor q_i b / (1 + |q|) \rfloor$. The $h^*$ formula of $q$ is the
integer polynomial $\sum_{b=0}^{|q|} z^{w(q,b)}$.

This definition gives only the polynomial, not a proof that it is the Ehrhart numerator.
That identification is a separate theorem: Braun–Davis–Solus, Theorem 2.2, for reflexive
weights; INTEGERS 24 (2024), A60, Theorem 5, for all positive weights.

## Sources

- Benjamin Braun, Robert Davis, and Liam Solus, *Detecting the integer decomposition property and Ehrhart unimodality in reflexive simplices*, Adv. in Appl. Math. 100 (2018), 122–142, Theorem 2.2; restated by Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article A60, Theorem 5.
