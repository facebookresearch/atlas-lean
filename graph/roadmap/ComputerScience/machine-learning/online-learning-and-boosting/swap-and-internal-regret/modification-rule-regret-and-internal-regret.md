# Regret against a family of modification rules; internal regret

Let $X$ be a finite set of actions, $T$ a number of rounds, and $p_t(i)$ real weights and $\ell_t(i)$ real losses, for rounds $t < T$ and actions $i \in X$. For a family $(F_j)_{j \in \iota}$ of maps $F_j : X \to X$ (memoryless modification rules), indexed by a nonempty finite set $\iota$, the regret against the family over $T$ rounds is

$$
R_F^T = \max_{j \in \iota} \sum_{t<T} \sum_{i \in X} p_t(i)\,\big(\ell_t(i) - \ell_t(F_j(i))\big).
$$

## Related topics

Each related statement below assumes $X\ne\varnothing$; the modification-regret definition above does not.

- [Regret against the constant maps is external regret](modification-regret-const-eq-external-re.md): when $\sum_{i} p_t(i) = 1$ for every round, the regret against the constant maps $(i \mapsto b)_{b \in X}$ is the external regret $\sum_{t<T}\sum_i p_t(i)\ell_t(i) - \min_b \sum_{t<T} \ell_t(b)$.
- [Regret against all maps is swap regret](modification-regret-id-eq-swap-regret.md): the regret against the family of all maps $X \to X$ is the swap regret.
- [Internal regret](internal-regret.md): the regret against the rules $f_{a \to b}$, which send $a$ to $b$ and fix every other action, indexed by all pairs $(a, b)$, those with $a = b$ included.
- [Internal regret as the best single switch](internal-regret-eq-sup.md): the internal regret is $\max_{(a, b)} \sum_{t<T} p_t(a)\bigl(\ell_t(a) - \ell_t(b)\bigr)$.
- [Internal regret is nonnegative](internal-regret-nonneg.md): the internal regret is nonnegative, since $f_{a \to a}$ is the identity, whose total gain is $0$.

## Sources

- Avrim Blum and Yishay Mansour, "Learning, Regret Minimization, and Equilibria", in N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), Algorithmic Game Theory, Cambridge University Press, 2007, Chapter 4, Section 4.2 (the model, modification rules, external, internal and swap regret); numbering of the authors' copy, https://www.cs.cmu.edu/~avrim/ML07/avrim/Papers/regret-chapter.pdf. They take every $p_t$ to be a probability distribution on the actions, losses in $[0,1]$, and the maximum over a finite set of modification rules; the definition above allows any real weights and losses.
- Avrim Blum and Yishay Mansour, "From External to Internal Regret", Journal of Machine Learning Research 8, 2007, 1307–1324, Section 2 (modification rules, and $F^{\mathrm{in}}$ with the identity), https://jmlr.csail.mit.edu/papers/volume8/blum07a/blum07a.pdf.
