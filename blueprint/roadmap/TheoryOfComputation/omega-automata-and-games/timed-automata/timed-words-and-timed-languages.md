# Timed words and timed languages

A *time sequence* is a sequence $\tau = \tau_0 \tau_1 \cdots$ of strictly positive real stamps, indexed by $\mathbb{N}$, that is unbounded above: for every $r \in \mathbb{R}$ there is an $n$ with $\tau_n > r$. In the strict convention, the default, the stamps are strictly increasing ($\tau_n < \tau_{n+1}$); in the weak convention they are nondecreasing ($\tau_n \le \tau_{n+1}$).

A *timed word* over a finite alphabet $\Sigma$ is a pair $(\sigma, \tau)$ of an infinite word $\sigma = \sigma_0 \sigma_1 \cdots \in \Sigma^\omega$ and a time sequence $\tau$ of the chosen convention; letter $\sigma_n$ occurs at stamp $\tau_n$. A *timed language* over $\Sigma$ is a set of timed words over $\Sigma$, all using the same convention.

For a timed language $L$, $\mathrm{Untime}(L)$ is the $\omega$-language of the words $\sigma \in \Sigma^\omega$ such that $(\sigma, \tau) \in L$ for some time sequence $\tau$ of $L$'s convention.

Alur and Dill and the automata pages using their notation number events from 1. Their event $i\ge1$ is event $i-1$ here, for both the letter and its stamp. In their run notation $\tau_0=0$ is the clock origin before any event, not this page’s first stamp.

## Sources

- R. Alur and D. L. Dill, "A theory of timed automata", *Theoretical Computer Science* 126(2):183–235, 1994: Definition 3.1 (time sequences, timed words and timed languages), the remark after it on weakly monotone time sequences, and Definition 3.3 (Untime).
