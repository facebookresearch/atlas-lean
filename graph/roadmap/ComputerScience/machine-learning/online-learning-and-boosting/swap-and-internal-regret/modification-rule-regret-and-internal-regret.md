# Regret against modification rules

Let $K$ be a finite type of actions, $T$ a number of
rounds, $p_t(i)$ real weights and $\ell_t(i)$ real losses, for rounds $t < T$ and actions
$i \in K$, and $(F_j)_{j \in \iota}$ a family of maps $F_j : K \to K$ (memoryless modification
rules), indexed by a nonempty finite type $\iota$. The regret against the family is

$$\max_{j \in \iota} \sum_{t < T} \sum_{i \in K} p_t(i) \bigl(\ell_t(i) - \ell_t(F_j(i))\bigr).$$

The type $K$ may be empty and $T$ may be $0$; then every sum is $0$, and so is the regret.

## Sources

- A. Blum and Y. Mansour, "Learning, Regret Minimization, and Equilibria", Chapter 4 of N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge University Press, 2007, Section 4.2, pp. 7–8 of the authors' copy (paraphrased: it defines this regret for a finite set of memoryless modification rules, probability distributions $p_t$ and losses in $[0, 1]$).
