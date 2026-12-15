# Uniform play is the only one-round minimax distribution against a switching comparator

For a distribution $p$ on a finite set of $N>0$ experts, the one-round excess of expected
loss over the loss of comparator action $a$ is $\sum_i p_i\ell_i-\ell_a$. This excess is at
most $1-1/N$ for every loss vector $\ell\in[0,1]^N$ and every action $a$ if and only if
$p_i=1/N$ for every expert $i$.

## Sources

- A. Blum and Y. Mansour, [*Learning, Regret Minimization, and Equilibria*](http://www.cs.cmu.edu/~avrim/ML10/regret-chapter.pdf), *Algorithmic Game Theory* (2007), Chapter 4, Theorem 4.1, pp. 8–9 of the author-hosted chapter, states the lower bound against unrestricted comparator paths. The one-round equivalence and uniqueness of the minimax distribution are proved here.
