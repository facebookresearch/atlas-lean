# Winning strategy of the system in a GR(1) game

Let $p_1, \dots, p_m$ and
$q_1, \dots, q_n$ be sets of states. A strategy $f$ of the system wins from a state $s$ for the
GR(1) condition $\bigwedge_{i} \mathbf{GF}\, p_i \to \bigwedge_{j} \mathbf{GF}\, q_j$ when every
$f$-compliant play from $s$ is won by the system: every finite one ends at a state where no input
is allowed, and every infinite one satisfies the GR(1) condition.

In the source, the game structure is finite and its winning condition is a formula of linear
temporal logic; in its GR(1) games, that formula is the GR(1) formula with Boolean formulas for
the $p_i$ and $q_j$.

## Sources

- R. Bloem, B. Jobstmann, N. Piterman, A. Pnueli and Y. Sa'ar, "Synthesis of Reactive(1) designs", *Journal of Computer and System Sciences* 78(3):911–938, 2012, numbering of the authors' preprint of 25 May 2011 (the version read): Sections 2.3 and 3.2.
