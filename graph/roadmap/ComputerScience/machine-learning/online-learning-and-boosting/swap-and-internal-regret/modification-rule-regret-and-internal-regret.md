# Regret against a family of modification rules; internal regret

Let $X$ be a finite nonempty set of $N$ actions, $p_t \in \mathbb{R}^X$ round weights (usually distributions) and $\ell_t \in \mathbb{R}^X$ losses. For a nonempty family $F$ of maps $f : X \to X$ (memoryless modification rules), the $F$-regret over $T$ rounds is

$$
R_F^T = \sup_{f \in F} \sum_{t<T} \sum_{i \in X} p_t(i)\,\big(\ell_t(i) - \ell_t(f(i))\big).
$$

Taking $F$ the constant maps gives external regret when every $p_t$ is a probability distribution on $X$; $F$ all maps gives swap regret; and $F^{\mathrm{in}} = \{ f_{a \to b} : a, b \in X\}$, where $f_{a\to b}$ sends $a$ to $b$ and fixes every other action, gives internal regret $\max_{a,b} \sum_{t<T} p_t(a)(\ell_t(a) - \ell_t(b))$, which is nonnegative because $f_{a \to a}$ is the identity.

## Remarks

Blum and Mansour take every $p_t$ to be a probability distribution on $X$ (the book chapter, Section 4.2; the journal paper, Section 2); this page allows any round weights, and without that condition the constant-map clause can fail (derived): with one action, one round, weight $2$ and loss $1$, the regret against the constant maps is $0$ and the external regret is $1$. They also take losses in $[0,1]$ (the book chapter, Section 4.2); every clause above is an identity in the losses and holds for real losses (derived).

The supremum is over a nonempty family: the sources take the maximum over a finite set of modification rules, which presupposes one.

The family $F^{\mathrm{in}}$ is that of the journal paper (Section 2), the $N(N-1)$ rules $F_{i,j}$, $i \ne j$, plus the identity; the book chapter (Section 4.2) takes the $N(N-1)$ rules $F_{i,j}$ alone.

## Depends on

- [External regret](../../../../GameTheory/noncooperative-games/no-regret-dynamics/external-and-swap-regret/external-regret.md)
- [Swap regret](../../../../GameTheory/noncooperative-games/no-regret-dynamics/external-and-swap-regret/swap-regret.md)

## Sources

- Avrim Blum and Yishay Mansour, "Learning, Regret Minimization, and Equilibria", in N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), Algorithmic Game Theory, Cambridge University Press, 2007, Chapter 4, Section 4.2 (the model, modification rules, external, internal and swap regret); the version read is the authors' copy, https://www.cs.cmu.edu/~avrim/ML07/avrim/Papers/regret-chapter.pdf.
- Avrim Blum and Yishay Mansour, "From External to Internal Regret", Journal of Machine Learning Research 8, 2007, 1307–1324, Section 2 (modification rules, and $F^{\mathrm{in}}$ with the identity), https://jmlr.csail.mit.edu/papers/volume8/blum07a/blum07a.pdf.
