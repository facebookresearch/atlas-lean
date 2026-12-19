# Swap regret can be $N - 1$ times internal regret

Let $N \ge 2$. Over $T = N$ rounds on
$N$ actions, uniform play, $p_t(i) = 1/N$, against the loss vector $(0, 1, \dots, 1)$ in every
round, with loss $0$ on the action $0$ and loss $1$ on the others, plays a probability
distribution in every round and has internal regret exactly $1$ and swap regret exactly $N - 1$.

## Sources

- derived here. A. Blum and Y. Mansour, "Learning, Regret Minimization, and Equilibria", Chapter 4 of *Algorithmic Game Theory*, Cambridge University Press, 2007 (numbering of the authors' copy, the version read), Section 4.1 (p. 6), note that swap regret can exceed internal regret by up to a factor $N$, without an example.
