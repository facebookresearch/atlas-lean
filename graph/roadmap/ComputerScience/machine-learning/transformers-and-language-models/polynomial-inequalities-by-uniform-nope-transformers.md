# Polynomial inequalities by uniform NoPE transformers

For every alphabet $\Sigma = \{a_1, \dots, a_m\}$ and every polynomial $p \in \mathbb{Z}[X_1, \dots, X_m]$ of degree $\ell \ge 1$, the language $L_{p>0} = \{w \in \Sigma^* : p(\Psi(w)) > 0\}$ belongs to $\mathrm{NoPE}$-$\mathrm{AHAT}[\le \ell, \mathrm{U}]$.

The proof homogenizes $p$ to $q = X_0^{\ell} p(X_1/X_0, \dots, X_m/X_0)$, so that $p(x) > 0$ if and only if $q(1, x) > 0$, and computes each monomial of $q$, with coefficient $1$, divided by $(|w|+1)^\ell$ with $\ell$ uniform layers.

The combination of the monomials is derived here. Since $f_T \ge 0$ for every transformer $T$, the source's claim that its transformer computes $f_T(w\triangleleft) = q(\Psi(w\triangleleft))/|w\triangleleft|^\ell$ (p. 16) fails where $q < 0$. Instead, write $q = \sum_i \alpha_i m_i$ with monomials $m_i$ of coefficient $1$. Parallel composition with $N(x, y) = \max(0, ax + by)$ for $a, b \ge 0$ builds transformers with $\ell$ uniform layers computing $S^+ = \sum_{\alpha_i > 0} \alpha_i m_i$ and $S^- = \sum_{\alpha_i < 0} |\alpha_i| m_i$, divided by $(|w|+1)^\ell$, exactly, an empty sum being computed by a transformer whose output is constantly $0$. A final parallel composition with $N(x, y) = \max(0, x - y)$ gives a transformer with $\ell$ uniform layers that accepts exactly when $S^+ > S^-$, that is, when $q(1, x) > 0$.

## Depends on

- [Transformers with averaging hard or softmax attention and no positional encoding](nope-transformers-with-averaging-hard-or-softmax-attention.md)
- [Semialgebraic languages of bounded degree](semialgebraic-languages-of-bounded-degree.md)

## Proof depends on

- [Products of letter frequencies by uniform NoPE transformers](products-of-letter-frequencies-by-uniform-nope-transformers.md)
- [Parallel composition of uniform NoPE transformers](parallel-composition-of-uniform-nope-transformers.md)

## Sources

- Marco Sälzer, Chris Köcher, Alexander Kozachinskiy, Georg Zetzsche and Anthony W. Lin, *The Counting Power of Transformers*, The Fourteenth International Conference on Learning Representations (ICLR 2026), 2026, proceedings PDF <https://proceedings.iclr.cc/paper_files/paper/2026/file/2d663ddbad415a8105473a9e7f048da1-Paper-Conference.pdf>, Appendix A.1, Proposition A.2, printed p. 14, proved after Lemma A.4, printed pp. 15–16.
